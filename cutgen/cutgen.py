#!/usr/bin/env python3
"""cutgen.py — certified case-cut (split) emitter for screen-layout units.  See README.md.

  cutgen.py emit TASK --case P [--case P2 ...] [--mode grid|chain] [--maxlen L] [--lenpos K] [--at K]
                 [--neg I:Q] [--extra C:STMT[::PROOF]] [--glue dsimp|intro] [--out DIR] [--force] [--check] [--alone]
  cutgen.py suggest TASK            usual case predicates for this statement (from mined.tsv)
  cutgen.py mine                    rebuild mined.tsv from split_*/
  cutgen.py check DIR [--alone]     rules + offline compile of DIR/Split.lean and the children (PASS/FAIL table)
  cutgen.py repro SPLITDIR [--check] regenerate a past cut from its parent statement and compare children

TASK = task id (prefix ok), task dir, Main.lean / split.json path, or a split_* dir (its orig_split.json / Split.lean).
Never runs og, never contacts the hub.
"""
import argparse, csv, glob, json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

OGR = os.environ.get('PNP_WORK', os.path.abspath('.'))
HERE = os.path.dirname(os.path.abspath(__file__))
MINED = os.path.join(HERE, 'mined.tsv')
LEANC = os.environ.get('LEAN_COMPILE', os.path.join(HERE, 'lib', 'lean_compile.sh'))
TASKROOTS = [os.environ.get('OG_HOME', '/nonexistent') + '/tasks/pnp'] + sorted(glob.glob(os.environ.get('OG_HOME', '/nonexistent') + '/agents/*/tasks/pnp'))
OPEN, CLOSE = '([{⟨⦃', ')]}⟩⦄'
ABSORB = ('∀', '∃', 'fun', 'λ', 'let', '∑', '∏', 'if', '⋃', '⋂')
MAXKIDS, MAXLEN, MAXDEPTH = 4, 2000, 7


class CutError(Exception):
    pass


# ---------------------------------------------------------------- text utilities
def depths(s):
    d = 0
    for i, ch in enumerate(s):
        if ch in CLOSE:
            d -= 1
        yield i, ch, d
        if ch in OPEN:
            d += 1


def split_top(s, sep):
    """split s at depth-0 occurrences of sep; a piece starting with a binder keyword absorbs the rest."""
    pieces, last = [], 0
    for i, ch, d in depths(s):
        if d == 0 and s.startswith(sep, i) and i >= last:
            cur = s[last:i].strip().lstrip('¬').strip()
            if any(cur.startswith(k) and (len(cur) == len(k) or not cur[len(k)].isalnum()) for k in ABSORB):
                break
            pieces.append(s[last:i])
            last = i + len(sep)
    pieces.append(s[last:])
    return pieces


def has_top(s, tokens):
    return [t for i, ch, d in depths(s) if d == 0 for t in tokens if s.startswith(t, i)]


def find_top(s, ch0, start=0):
    for i, ch, d in depths(s):
        if i >= start and d == 0 and ch == ch0:
            return i
    return -1


def norm(s):
    return re.sub(r'\s+', '', s)


def wrapped(p):
    """p is `( … )` with the first paren closing at the very end"""
    p = p.strip()
    if not p.startswith('('):
        return False
    d = 0
    for i, ch in enumerate(p):
        d += (ch in OPEN) - (ch in CLOSE)
        if d == 0:
            return i == len(p) - 1
    return False


def unparen(p):
    p = p.strip()
    while wrapped(p):
        p = p[1:-1].strip()
    return p


def paren(p):
    """parenthesize a conjunct/literal only when needed (top-level connective, binder, comma)"""
    p = p.strip()
    if wrapped(p):
        return p
    q = p.lstrip('¬').strip()
    if has_top(p, ['∧', '∨', '↔', '→', ',', ':=']) or any(
            q.startswith(k) and (len(q) == len(k) or not q[len(k)].isalnum()) for k in ABSORB):
        return '(' + p + ')'
    return p


# ---------------------------------------------------------------- statement sources
def find_task_dir(tid):
    for r in TASKROOTS:
        hits = glob.glob(os.path.join(r, tid + '*'))
        if hits:
            return hits[0]
    return None


def parse_split_lean(lean, nkids=None):
    """header, theorem name, children list, parent from a split file `theorem N : (c1) → … → (parent) := …`."""
    mm = list(re.finditer(r'theorem\s+(OG\.Split\.\S+)\s*:\s*', lean)) or list(re.finditer(r'theorem\s+(\S+)\s*:\s*', lean))
    if not mm:
        raise CutError('no theorem in split file')
    m = mm[0]
    k = m.start()
    header = lean[:k]
    name, s = m.group(1), lean[m.end():]
    groups, i = [], 0
    while True:
        while s[i].isspace():
            i += 1
        if s[i] != '(':
            raise CutError('cannot parse split file arrows')
        d = 0
        for j in range(i, len(s)):
            if s[j] in OPEN:
                d += 1
            elif s[j] in CLOSE:
                d -= 1
                if d == 0:
                    break
        groups.append(s[i + 1:j])
        rest = s[j + 1:].lstrip()
        if rest.startswith('→'):
            i = len(s) - len(rest) + 1
            continue
        break
    return header, name, groups[:-1], groups[-1]


def load_task(arg):
    """-> dict(header, name, parent, dir, rules, pack, past_children)"""
    t = {'dir': None, 'rules': '', 'pack': None, 'past': None, 'id': None}
    p = arg
    if not os.path.exists(p):
        p = find_task_dir(arg)
        if not p:
            raise CutError('task not found: ' + arg)
    if os.path.isfile(p):
        f, p = p, os.path.dirname(os.path.abspath(p))
    else:
        f = None
    base = os.path.basename(os.path.abspath(p))
    if base.startswith('split_'):                      # a past cut folder
        t['id'] = base[6:]
        sl = open(os.path.join(p, 'Split.lean')).read()
        h, n, kids, par = parse_split_lean(sl)
        t['past'] = kids
        oj = os.path.join(p, 'orig_split.json')
        if os.path.exists(oj):
            ol = json.load(open(oj))['lean']
            h, n, _, par = parse_split_lean(ol)
        t.update(header=h, name=n, parent=par)
        td = find_task_dir(t['id'])
        if td:
            t['dir'] = td
    else:
        t['dir'] = p
        t['id'] = base[:12]
        sj = f if (f and f.endswith('.json')) else os.path.join(p, 'split.json')
        mf = f if (f and f.endswith('.lean')) else os.path.join(p, 'Main.lean')
        if os.path.exists(sj):
            h, n, _, par = parse_split_lean(json.load(open(sj))['lean'])
            t.update(header=h, name=n, parent=par)
        elif os.path.exists(mf):
            ml = open(mf).read()
            k = ml.index('theorem ')
            m = re.match(r'theorem\s+(\S+)\s*:\s*', ml[k:])
            nm = m.group(1)
            body = ml[k + m.end():]
            body = body[:body.rindex(':=')].rstrip()
            t.update(header=ml[:k], name=nm.replace('OG.', 'OG.Split.', 1), parent=body)
        else:
            raise CutError('no split.json / Main.lean in ' + p)
    if t['dir']:
        rf = os.path.join(t['dir'], 'split-rules.txt')
        if os.path.exists(rf):
            t['rules'] = open(rf).read()
        pf = os.path.join(t['dir'], 'pack.json')
        if os.path.exists(pf):
            try:
                t['pack'] = json.load(open(pf))
            except Exception:
                pass
    return t


# ---------------------------------------------------------------- statement structure
def item_starts(stmt):
    """positions where a top-level item may start: text start, after depth-0 `;`, column-0 lines."""
    starts = [len(stmt) - len(stmt.lstrip())]
    for i, ch, d in depths(stmt):
        if d != 0:
            continue
        if ch == ';' or (ch == '\n' and i + 1 < len(stmt) and not stmt[i + 1].isspace()):
            j = i + 1
            while j < len(stmt) and stmt[j].isspace():
                j += 1
            starts.append(j)
    return sorted(set(starts))


def prune_lead(lead, rest):
    """drop top-level lets that nothing after them (nor `rest`) mentions (used after unfolding `¬ NAME arg`)."""
    st = item_starts(lead) + [len(lead)]
    items = [lead[x:y] for x, y in zip(st, st[1:])]
    pre = lead[:st[0]]
    changed = True
    while changed:
        changed = False
        for i in range(len(items) - 1, -1, -1):
            m = re.match(r'let\s+([^\s:(]+)', items[i])
            later = ''.join(items[i + 1:]) + rest
            if m and not re.search(r'(?<![\w.])%s(?![\w])' % re.escape(m.group(1)), later):
                del items[i]
                changed = True
                break
    return pre + ''.join(items)


def split_lead(stmt):
    """(lead, core): lead = the leading top-level `let …` items (kept verbatim), core = the rest."""
    for j in item_starts(stmt):
        if not re.match(r'let\s', stmt[j:]):
            return stmt[:j], stmt[j:]
    raise CutError('statement is only lets?')


def let_names(lead):
    return [re.match(r'let\s+([^\s:(]+)', lead[j:]).group(1) for j in item_starts(lead)
            if re.match(r'let\s+([^\s:(]+)', lead[j:])]


def binder_names(b):
    b = b.strip()
    names = []
    if b.startswith('('):
        k, d, st = 0, 0, None
        for i, ch in enumerate(b):
            if ch in OPEN:
                d += 1
                if d == 1:
                    st = i
            elif ch in CLOSE:
                d -= 1
                if d == 0:
                    grp = b[st + 1:i]
                    names += grp[:find_top(grp, ':')].split()
    else:
        c = find_top(b, ':')
        names = (b[:c] if c >= 0 else b).split()
    return names


def parse_core(core):
    """shape E: ¬ ∃ binders, c1 ∧ … ∧ cn ;  shape F: ∀ binders, h1 → … → concl."""
    m = re.match(r'(\s*¬\s*∃\s*)', core)
    shape, sep = 'E', '∧'
    if not m:
        m = re.match(r'(\s*∀\s*)', core)
        shape, sep = 'F', '→'
        if not m:
            raise CutError('core is neither `¬ ∃ …`, `¬ NAME arg` (let NAME := fun p => ∃ …) nor `∀ …`')
    rest = core[m.end():]
    c = find_top(rest, ',')
    binders, body = rest[:c], rest[c + 1:]
    pieces = split_top(body, sep)
    bad = [p for p in pieces[:-1] if has_top(p, ['→', '↔'] if shape == 'E' else ['↔', '∧', '∨'])]
    if bad:
        raise CutError('top-level connective inside a conjunct/hypothesis (precedence unclear): ' + bad[0][:80])
    if shape == 'F' and len(pieces) < 2:
        raise CutError('∀-statement without hypotheses')
    return {'shape': shape, 'head': m.group(1) + binders + ',', 'binders': binders, 'body': body,
            'names': binder_names(binders), 'pieces': pieces, 'sep': sep}


def w_conj(piece):
    """∀ w : List _, h1 → … → rest  ->  (w, head, hyps, rest) or None"""
    piece = unparen(piece) if wrapped(piece) else piece
    m = re.match(r'(\s*∀\s*(\w+)\s*:\s*List\b[^,]*,)', piece)
    if not m:
        return None
    pcs = split_top(piece[m.end():], '→')
    return m.group(2), m.group(1), pcs[:-1], pcs[-1]


# ---------------------------------------------------------------- emitter
def let_value(lead, name):
    st = item_starts(lead) + [len(lead)]
    for x, y in zip(st, st[1:]):
        m = re.match(r'let\s+%s\s*(?::[^=]*)?:=\s*' % re.escape(name), lead[x:y])
        if m:
            return lead[x + m.end():y].rstrip().rstrip(';').rstrip()
    return None


def unfold_core(lead, core):
    """`¬ NAME ARG` with `let NAME := fun (p : T) => ∃ …` in the lead  ->  `¬ ∃ …[p := ARG]` (else core)."""
    m = re.match(r'\s*¬\s*([A-Za-z_]\w*)\s+(.+?)\s*$', core, re.S)
    if not m or m.group(1) not in let_names(lead):
        return core, None
    v = let_value(lead, m.group(1))
    f = v and re.match(r'(?:fun|λ)\s*(?:\(\s*([A-Za-z_]\w*)\s*:[^)]*\)|([A-Za-z_]\w*))\s*=>\s*', v)
    if not f:
        return core, None
    p, arg = f.group(1) or f.group(2), m.group(2).strip()
    if not wrapped(arg) and not re.fullmatch(r'[\w.]+', arg):
        arg = '(' + arg + ')'
    body = re.sub(r'(?<![\w.])%s(?![\w])' % re.escape(p), lambda _: arg, v[f.end():])
    if not re.match(r'\s*∃', body):
        return core, None
    return '¬ ' + body.strip(), m.group(1)


def parse_nodes(body, sep, group=True):
    """conjunct list; a wrapped piece that is itself a conjunction becomes a nested group."""
    out = []
    for p in split_top(body, sep):
        s = p.strip()
        if group and sep == '∧' and wrapped(s) and has_top(unparen(s), ['∧']) and \
                not any(unparen(s).startswith(k) for k in ABSORB):
            i0, i1 = p.index('('), p.rindex(')')
            out.append({'t': 'grp', 'pre': p[:i0], 'post': p[i1 + 1:], 'kids': parse_nodes(p[i0 + 1:i1], sep)})
        else:
            out.append({'t': 'leaf', 's': p})
    return out


def flat(nodes, path=()):
    for i, n in enumerate(nodes):
        if n['t'] == 'grp':
            yield from flat(n['kids'], path + (i,))
        else:
            yield path + (i,), n


def get(nodes, path):
    for i in path[:-1]:
        nodes = nodes[i]['kids']
    return nodes, path[-1]


def render(nodes, sep):
    return sep.join(n['s'] if n['t'] == 'leaf' else n['pre'] + '(' + render(n['kids'], sep) + ')' + n['post']
                    for n in nodes)


def render_args(nodes):
    return ', '.join(n['arg'] if n['t'] == 'leaf' else '⟨' + render_args(n['kids']) + '⟩' for n in nodes)


def wtransform(piece, maxlen, lenpos, keep_inner):
    W = w_conj(piece)
    if not W:
        raise CutError('--maxlen: no `∀ w : List _, …` conjunct')
    w, whead, hyps, wrest = W
    lenre = re.compile(r'^\s*%s\.length\s*≤\s*(\d+)\s*$' % re.escape(w))
    old = [i for i, h in enumerate(hyps) if lenre.match(h)]
    hoist = None if keep_inner else re.search(r'\(\s*%s\.length\s*≤\s*(\d+)\s*→\s*' % re.escape(w), wrest)
    if hoist:
        if int(hoist.group(1)) < maxlen:
            raise CutError('inner bound %s < --maxlen' % hoist.group(1))
        wrest = wrest[:hoist.start() + 1] + wrest[hoist.end():]
    xs = ['a%d' % i for i in range(len(hyps))]
    if old:
        j = old[0]
        if int(lenre.match(hyps[j]).group(1)) < maxlen:
            raise CutError('statement already restricts to words ≤ %s' % lenre.match(hyps[j]).group(1))
        hyps = hyps[:j] + [' %s.length ≤ %d ' % (w, maxlen)] + hyps[j + 1:]
        cx, ox = xs[:j] + ['hl'] + xs[j + 1:], xs[:j] + ['(by omega)'] + xs[j + 1:]
    else:
        j = min(lenpos, len(hyps))
        hyps = hyps[:j] + [' %s.length ≤ %d ' % (w, maxlen)] + hyps[j:]
        cx, ox = xs[:j] + ['hl'] + xs[j:], xs
    if not hoist:
        g = ('term', 'fun %s %s => hw %s %s' % (w, ' '.join(cx), w, ' '.join(ox)))
    else:
        g = ('tac', ['intro %s %s' % (w, ' '.join(cx)), 'have h := hw %s %s' % (w, ' '.join(ox)), 'first',
                     '| exact h',
                     '| (intro c; exact ⟨(h c).1, fun hg => (h c).2 (by omega) hg⟩)',
                     '| (intro c; exact ⟨(h c).1, (h c).2 (by omega)⟩)',
                     '| (intro c; exact (h c).2 (by omega))',
                     '| (intros; simp_all)'])
    lead_ws = piece[:len(piece) - len(piece.lstrip())] if wrapped(piece) else ''
    new = whead + '→'.join(hyps + [wrest])
    if wrapped(piece):
        new = lead_ws + '(' + new + ')' + piece[len(piece.rstrip()):]
    return new, g


def build(t, cases, mode='grid', maxlen=None, lenpos=1, at=0, negs=None, extras=None, glue=None, keep_inner=False):
    negs, extras = negs or {}, extras or {}
    lead, core0 = split_lead(t['parent'])
    core, unfolded = unfold_core(lead, core0)
    S = parse_core(core)
    names = S['names']
    lets = let_names(lead)
    if glue is None:
        toks = set(re.findall(r'[A-Za-z_][\w.]*', ' '.join(cases) + ' '.join(e[0] for e in extras.values())))
        glue = 'intro' if toks & set(lets) else 'dsimp'
    k = len(cases)
    if mode == 'grid':
        leaves = [tuple((j >> (k - 1 - i)) & 1 == 0 for i in range(k)) for j in range(2 ** k)]
    else:  # chain: P1 | ¬P1∧P2 | … | ¬P1∧…∧¬Pk
        leaves = [tuple([False] * i + [True]) for i in range(k)] + [tuple([False] * k)]
    n = len(leaves)
    if n > MAXKIDS:
        raise CutError('%d children > %d (use --mode chain or fewer cases)' % (n, MAXKIDS))
    if maxlen is not None and not isinstance(maxlen, list):
        maxlen = [maxlen]
    if maxlen is not None:
        if S['shape'] != 'E':
            raise CutError('--maxlen only for `¬ ∃ …, … ∧ ∀ w …` statements')
        if len(maxlen) == 1:
            maxlen = maxlen * n
        if len(maxlen) != n:
            raise CutError('--maxlen needs 1 or %d values' % n)
    nodes = parse_nodes(S['body'], S['sep'], S['shape'] == 'E')
    fl = list(flat(nodes))
    nleaf = len(fl) if S['shape'] == 'E' else len(fl) - 1          # F: last piece is the conclusion
    for i, (p, nd) in enumerate(fl[:nleaf]):
        nd['arg'] = 'q%d' % (i + 1)
    wpath = None
    if maxlen is not None:
        ws_ = [p for p, nd in fl if w_conj(nd['s'])]
        if not ws_:
            raise CutError('--maxlen: no `∀ w : List _, …` conjunct')
        wpath = ws_[-1]
        get(nodes, wpath)[0][wpath[-1]]['arg'] = 'hw'
    if not 0 <= at <= nleaf:
        raise CutError('--at out of range 0..%d' % nleaf)
    pattern = render_args(nodes) if S['shape'] == 'E' else ''
    hc = ['hc%d' % (i + 1) for i in range(k)]

    def lit(i, pos):
        if pos:
            return paren(cases[i])
        return paren(negs[i]) if i in negs else '¬' + paren(cases[i])

    def hyp(i, pos):
        return '(by push_neg at %s; exact %s)' % (hc[i], hc[i]) if not pos and i in negs else hc[i]

    import copy
    children, glues = [], []
    for ci, leaf in enumerate(leaves):
        cn = copy.deepcopy(nodes)
        wg = None
        if wpath is not None:
            lst, ix = get(cn, wpath)
            lst[ix]['s'], wg = wtransform(lst[ix]['s'], maxlen[ci], lenpos, keep_inner)
            lst[ix]['arg'] = wg[1] if wg[0] == 'term' else '?_'
        if at == nleaf:                              # append after the last conjunct / hypothesis
            p_at = fl[at - 1][0]
            lst, ix = get(cn, p_at)
            lst[ix]['s'] = lst[ix]['s'].rstrip() + ' '
            ix += 1
            ws = ' '
        else:
            p_at = fl[at][0]
            while len(p_at) > 1 and p_at[-1] == 0:   # front of a group: insert before the group
                p_at = p_at[:-1]
            lst, ix = get(cn, p_at)
            ws = re.match(r'\s*', lst[ix]['s'] if lst[ix]['t'] == 'leaf' else lst[ix]['pre']).group(0) or ' '
        ins = [(lit(i, pos), hyp(i, pos)) for i, pos in enumerate(leaf)]
        if ci in extras:
            ins.append((paren(extras[ci][0]), '(%s)' % (extras[ci][1] or 'by first | assumption | omega | tauto')))
        lst[ix:ix] = [{'t': 'leaf', 's': ws + x + ' ', 'arg': h} for x, h in ins]
        body_txt = S['head'] + render(cn, S['sep'])
        children.append((prune_lead(lead, body_txt) if unfolded else lead) + body_txt)
        if S['shape'] == 'F':
            args = names + [h for _, h in ins[:]] if at == 0 else None
            fargs = [nd['arg'] for _, nd in list(flat(cn))[:-1]]
            glues.append(('exact', 'h%d %s' % (ci + 1, ' '.join(names + fargs)), None))
        else:
            glues.append(('exact' if not wg or wg[0] == 'term' else 'refine',
                          'h%d ⟨%s⟩' % (ci + 1, ', '.join(names) + ', ' + render_args(cn)),
                          wg[1] if wg and wg[0] == 'tac' else None))
    hs = ' '.join('h%d' % (i + 1) for i in range(n))
    L = ['  intro ' + hs]
    if glue == 'dsimp':
        L.append('  dsimp only at %s ⊢' % hs)
    else:
        L.append('  intro ' + ' '.join(lets))
    if S['shape'] == 'E':
        L.append('  rintro ⟨%s⟩' % ', '.join(names + [pattern]))
    else:
        L.append('  intro %s' % ' '.join(names + ['q%d' % (i + 1) for i in range(nleaf)]))

    def leaf_lines(ci, ind):
        kw, term, tac = glues[ci]
        return [ind + kw + ' ' + term] + ([ind + x for x in tac] if tac else [])

    def tree(prefix, ind):
        cand = [ci for ci, lf in enumerate(leaves) if lf[:len(prefix)] == prefix]
        if len(cand) == 1 and (len(prefix) == k or mode == 'chain'):
            return leaf_lines(cand[0], ind)
        i = len(prefix)
        out = [ind + 'by_cases %s : %s' % (hc[i], cases[i].strip())]
        for pos in (True, False):
            sub = tree(prefix + (pos,), ind + '  ')
            out.append(ind + '· ' + sub[0][len(ind) + 2:])
            out += sub[1:]
        return out
    L += tree((), '  ')
    arrows = ' → '.join('(%s)' % c for c in children)
    lean = t['header'] + 'theorem %s : %s → (%s) := by\n%s\n' % (t['name'], arrows, t['parent'], '\n'.join(L))
    return {'children': children, 'lean': lean, 'lead': lead, 'glue': glue, 'leaves': leaves, 'unfolded': unfolded}


def write_out(t, res, out, force):
    os.makedirs(out, exist_ok=True)
    files = {'Split.lean': res['lean'],
             'split.json': json.dumps({'og_split': 1, 'children': res['children'], 'lean': res['lean']},
                                      ensure_ascii=False),
             'Children.lean': t['header'] + ''.join('theorem child%d : (%s) := sorry\n\n' % (i, c)
                                                    for i, c in enumerate(res['children']))}
    for fn, txt in files.items():
        p = os.path.join(out, fn)
        if os.path.exists(p):
            if not force:
                raise CutError('%s exists (use --out elsewhere or --force; old file is backed up)' % p)
            os.replace(p, p + '.bak-2026-12-16-cutgen')
        open(p, 'w').write(txt)
    return out


# ---------------------------------------------------------------- validation
FORBID = [(r'\bmatch\b', 'match'), (r'\bby\b', 'by'), (r'--|/-', 'comment'), (r'"', 'string'),
          (r"(?<![\w'])'(\\.|[^'\\])'", 'char literal'), (r'`', 'name literal'), (r'[«»]', 'guillemets'),
          (r'[\x00-\x08\x0b-\x1f\x7f​-‏ -‮⁠-⁤﻿]', 'control/invisible')]


def rule_checks(t, children, lead):
    rows = []
    mx = MAXKIDS
    m = re.search(r'children:\s*(\d+)\s*to\s*(\d+)', t.get('rules', ''))
    if m:
        mx = min(mx, int(m.group(2)))
    rows.append(('#children', 2 <= len(children) <= mx, '%d (2..%d)' % (len(children), mx)))
    rows.append(('distinct', len(set(map(norm, children))) == len(children) and
                 norm(t['parent']) not in map(norm, children), 'children differ from each other and parent'))
    pk = t.get('pack') or {}
    m = re.search(r'depth\s*(\d+)', json.dumps(pk.get('ask', ''), ensure_ascii=False))
    if m:   # hub split.max_depth = 8: a task AT depth 8 cannot be cut (bfe5f7dca4c4 REFUSED over-depth)
        rows.append(('depth', int(m.group(1)) <= MAXDEPTH, 'task depth %s (cut allowed ≤%d)' % (m.group(1), MAXDEPTH)))
    else:
        rows.append(('depth', True, 'no "(depth N)" in ask: shallow/unknown'))
    sp = pk.get('split')
    if isinstance(sp, dict) and 'open' in sp:
        rows.append(('split open', bool(sp['open']), 'pack.split.open=%s' % sp['open']))
    if re.search(r'\bmatch\b', t['parent']):
        rows.append(('parent match', False, 'statement contains match: cannot be split'))
    for i, c in enumerate(children):
        body = len(c) - len(lead) if c.startswith(lead) else len(c)
        rows.append(('child%d size' % i, body <= MAXLEN,
                     '%d outside lead, %d full%s' % (body, len(c), ' (WARN full>2000)' if len(c) > MAXLEN else '')))
        bad = [nm for rx, nm in FORBID if re.search(rx, c)]
        rows.append(('child%d text' % i, not bad, 'forbidden: ' + ','.join(bad) if bad else 'ok'))
    opens = set(re.findall(r'\bopen\s+([\w.]+(?:\s+[A-Z][\w.]*)*)', ' '.join(children)))
    if opens:
        rows.append(('open ns', True, 'checked by compile: ' + ' '.join(sorted(opens))))
    return rows


def compile_file(path):
    t0 = time.time()
    env = dict(os.environ)
    p = subprocess.run([LEANC, os.path.abspath(path)], capture_output=True, text=True, env=env)
    out = (p.stdout + p.stderr)
    errs = [l for l in out.splitlines() if ': error' in l or 'error:' in l]
    warn_sorry = 'declaration uses \'sorry\''
    return {'ok': p.returncode == 0 and not errs, 'secs': time.time() - t0, 'out': out, 'errs': errs,
            'sorry': warn_sorry in out}


def check_dir(d, t=None, alone=False, lead=None):
    sj = json.load(open(os.path.join(d, 'split.json')))
    kids = sj['children']
    if t is None:
        h, n, _, par = parse_split_lean(sj['lean'])
        t = {'header': h, 'name': n, 'parent': par, 'rules': '', 'pack': None}
        td = find_task_dir(os.path.basename(os.path.abspath(d))[6:])
        if td:
            t2 = load_task(td)
            t['rules'], t['pack'] = t2['rules'], t2['pack']
    if lead is None:
        lead = split_lead(t['parent'])[0]
    rows = rule_checks(t, kids, lead)
    jobs = [('Split.lean', os.path.join(d, 'Split.lean'), None)]
    if alone:
        for i, c in enumerate(kids):
            p = os.path.join(d, 'child%d.lean' % i)
            open(p, 'w').write(t['header'] + 'theorem child%d : (%s) := sorry\n' % (i, c))
            jobs.append(('child%d alone' % i, p, i))
    else:
        jobs.append(('children', os.path.join(d, 'Children.lean'), None))
    with ThreadPoolExecutor(2) as ex:                      # never more than 2 compiles at once
        res = list(ex.map(lambda j: compile_file(j[1]), jobs))
    for (nm, p, _), r in zip(jobs, res):
        info = '%.0fs' % r['secs']
        if nm == 'Split.lean' and r['sorry']:
            r['ok'] = False
            info += ' uses sorry'
        if not r['ok']:
            info += ' ' + ((r['errs'][0] if r['errs'] else r['out'].strip()[-200:]).replace('\n', ' ')[:200])
            open(p + '.log', 'w').write(r['out'])
        rows.append(('compile ' + nm, r['ok'], info))
    if any('w.length ≤' in c for c in kids):          # a "words ≤ L" cut
        g = subprocess.run(['python3', '-I', os.environ.get('SCREENWIT', 'screenwit.py'), 'gatesplit',
                            os.path.abspath(d), '--cores', '3', '--timeout', '600'], capture_output=True, text=True)
        last = (g.stdout.strip().splitlines() or ['no output'])[-1]
        rows.append(('screenwit gate', g.returncode != 1, last[:200]))   # exit 1 = a child has a witness/known false
    return rows


def table(rows):
    w = max(len(r[0]) for r in rows)
    for nm, ok, info in rows:
        print('%-*s  %s  %s' % (w, nm, 'PASS' if ok else 'FAIL', info))
    allok = all(r[1] for r in rows)
    print('OVERALL', 'PASS' if allok else 'FAIL')
    return allok


# ---------------------------------------------------------------- mining
def cluster_of():
    cl = {}
    p = OGR + '/work/notes/famscan/tasks.tsv'
    if os.path.exists(p):
        for r in csv.DictReader(open(p), delimiter='\t'):
            cl[r['id']] = r['cluster']
    return cl


def infer(t):
    """infer emit parameters of a past cut from its children vs parent (None if not a case cut)."""
    lead, core = split_lead(t['parent'])
    core = unfold_core(lead, core)[0]
    S = parse_core(core)
    P = [norm(nd['s']) for _, nd in flat(parse_nodes(S['body'], S['sep'], S['shape'] == 'E'))]
    info = {'cases': [], 'maxlen': None, 'at': 0, 'mode': 'grid', 'negs': {}}
    pols, mls = [], []
    for c in t['past']:
        if norm(c[:len(lead)]) != norm(lead):
            return None
        S2 = parse_core(split_lead(c)[1])
        if S2['shape'] != S['shape'] or norm(S2['head']) != norm(S['head']):
            return None
        Q = [nd['s'] for _, nd in flat(parse_nodes(S2['body'], S2['sep'], S2['shape'] == 'E'))]
        lits, at, ml = [], None, None
        for i, q in enumerate(Q):
            if norm(q) in P:
                continue
            W2 = w_conj(q)
            if W2:
                m = [j for j, h in enumerate(W2[2]) if re.match(r'\s*%s\.length\s*≤\s*\d+\s*$' % W2[0], h)]
                if m:
                    ml = int(re.search(r'(\d+)\s*$', W2[2][m[0]]).group(1))
                    info['lenpos'] = m[0]
                    info['keep_inner'] = bool(re.search(r'\(\s*%s\.length\s*≤' % W2[0], W2[3]))
                    continue
            if at is None:
                at = i
            lits.append(q.strip())
        if not lits or len(Q) - len(lits) != len(P):
            return None
        info['at'] = at
        pols.append(lits)
        mls.append(ml)
    if any(m is not None for m in mls):
        if None in mls:
            return None
        info['maxlen'] = mls[0] if len(set(mls)) == 1 else mls
    pos = []
    for lits in pols:
        for l in lits:
            if not l.startswith('¬') and norm(l) not in map(norm, pos):
                pos.append(l)
    cases = [unparen(x) for x in pos]
    k = len(cases)
    if k == 0 or k > 3:
        return None
    if k == 2 and len(pols) == 2 and all(len(x) == 1 for x in pols):   # P | Q written as two cases
        info['cases'], info['negs'] = [cases[0]], {0: cases[1]}
        return info
    if len(pols) == k + 1 and k > 1:
        info['mode'] = 'chain'
    # literals that are neither P nor ¬(P): explicit negated forms
    others = [l for lits in pols for l in lits
              if norm(l) not in map(norm, pos) and not any(norm(l) == norm('¬' + paren(c)) for c in cases)]
    if others:
        if k == 1:
            info['negs'] = {0: unparen(others[0])}
        else:
            return None
    info['cases'] = cases
    return info


def mine():
    cl = cluster_of()
    rows = []
    for d in sorted(glob.glob(OGR + '/split_*')):
        if not os.path.exists(d + '/Split.lean'):
            continue
        tid = os.path.basename(d)[6:]
        sl = open(d + '/Split.lean').read()
        sl = sl[sl.find('theorem OG.Split'):] if 'theorem OG.Split' in sl else sl   # not the in-file lemmas
        preds, ln = [], sl.split('\n')
        for i, l in enumerate(ln):
            m = re.match(r'(\s*)(?:· )?by_cases\s+\w+\s*:\s*(.*)', l)
            if m:
                p, ind = m.group(2), len(m.group(1))
                for l2 in ln[i + 1:]:              # multi-line predicate: deeper-indented continuation lines
                    if len(l2) - len(l2.lstrip()) > ind + 2 and not l2.lstrip().startswith('·'):
                        p += ' ' + l2.strip()
                    else:
                        break
                preds.append(p)
        if not preds:
            continue
        hi = os.path.exists(d + '/add.log') and 'HANDED IN' in open(d + '/add.log').read()
        try:
            inf = infer(load_task(d))
        except Exception as e:
            inf = None
        ml = inf and inf['maxlen']
        for p in preds:
            rows.append((cl.get(tid, '?'), re.sub(r'\s+', ' ', p.split('<;>')[0].strip()), '/'.join(map(str, ml)) if isinstance(ml, list) else str(ml or ''), tid,
                         'handed_in' if hi else 'local', 'template' if inf else 'manual'))
    with open(MINED, 'w') as f:
        f.write('cluster\tpredicate\tmaxlen\tcut\tstatus\temit\n')
        for r in rows:
            f.write('\t'.join(r) + '\n')
    print('wrote %s: %d predicate uses from %d cuts' % (MINED, len(rows), len(set(r[3] for r in rows))))


def canon(p):
    return re.sub(r'\(\s*(\w+)\s*,\s*(\w+)\s*\)', r'(\1,\2)', re.sub(r'\s+', ' ', p.strip()))


SUGGEST_OK = {'i', 'j', 'k', 't', 'e', 'p', 'q', 'none', 'some', 'false', 'true', 'det', 'Matrix', 'of', 'List',
              'foldl', 'fun', 'mulVec'}


def suggest(t):
    if not os.path.exists(MINED):
        mine()
    cl = cluster_of().get(t['id'], '?')
    lead, core = split_lead(t['parent'])
    S = parse_core(unfold_core(lead, core)[0])
    names = set(S['names']) | set(let_names(lead))
    agg = {}
    for r in csv.DictReader(open(MINED), delimiter='\t'):
        p = canon(r['predicate'])
        a = agg.setdefault(p, {'same': 0, 'all': 0, 'ml': set(), 'ex': r['cut']})
        a['all'] += 1
        a['same'] += r['cluster'] == cl
        if r['maxlen']:
            a['ml'].add(r['maxlen'])
    caps = set(re.findall(r'\b([A-Z][A-Za-z0-9]*)\b', core))
    out = []
    for p, a in agg.items():
        words = set(re.findall(r'[A-Za-z_]\w*', t['parent']))
        used = set(re.findall(r'[A-Za-z_]\w*', p)) - SUGGEST_OK
        if used - words - names:
            continue
        out.append((a['same'], a['all'], p, a))
    out.sort(key=lambda x: (-x[0], -x[1]))
    W = w_conj(S['pieces'][-1]) if S['shape'] == 'E' else None
    print('task %s cluster %s shape %s binders %s%s' % (t['id'], cl, S['shape'], ' '.join(S['names']),
                                                       '' if W else '  (no ∀ w conjunct: no --maxlen)'))
    print('same-cluster  all  usual --maxlen  predicate   (example cut)')
    for s, a_, p, a in out[:12]:
        print('%5d %5d  %-8s  --case %r   (split_%s)' % (s, a_, ','.join(sorted(a['ml'])) or '-', p, a['ex']))


# ---------------------------------------------------------------- repro
def repro(d, do_check):
    try:
        t = load_task(d)
        inf = infer(t)
    except (CutError, ValueError, IndexError, AttributeError) as e:
        print('not a template case cut (parse: %s): %s' % (str(e)[:80], d))
        return False
    if not inf or not inf['cases']:
        print('not a template case cut:', d)
        return False
    res = build(t, inf['cases'], mode=inf['mode'], maxlen=inf['maxlen'], lenpos=inf.get('lenpos', 1),
                at=inf['at'], negs=inf['negs'], keep_inner=inf.get('keep_inner', False))
    same = [norm(a) == norm(b) for a, b in zip(res['children'], t['past'])] + [len(t['past']) == len(res['children'])]
    out = os.path.join(HERE, 'repro', os.path.basename(d))
    write_out(t, res, out, True)
    print('%s cases=%s neg=%s mode=%s maxlen=%s at=%s glue=%s children_identical=%s' % (
        os.path.basename(d), inf['cases'], inf['negs'], inf['mode'], inf['maxlen'], inf['at'], res['glue'], all(same)))
    if not all(same):
        for a_, b_ in zip(res['children'], t['past']):
            x, y = norm(a_), norm(b_)
            if x != y:
                j = next((i for i in range(min(len(x), len(y))) if x[i] != y[i]), min(len(x), len(y)))
                print('  first diff: new …%s… / past …%s…' % (x[max(0, j - 40):j + 40], y[max(0, j - 40):j + 40]))
                break
    ok = all(same)
    if do_check:
        ok = table(check_dir(out, t, lead=res['lead'])) and ok
    return ok


# ---------------------------------------------------------------- cli
def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('cmd', choices=['emit', 'suggest', 'mine', 'check', 'repro'])
    ap.add_argument('target', nargs='?')
    ap.add_argument('--case', action='append', default=[])
    ap.add_argument('--mode', choices=['grid', 'chain'], default='grid')
    ap.add_argument('--maxlen', help='L, or L0,L1,… one per child')
    ap.add_argument('--lenpos', type=int, default=1, help='insert w.length ≤ L after this many hypotheses (default 1)')
    ap.add_argument('--at', type=int, default=0, help='insert the case conjunct before conjunct #K (default 0)')
    ap.add_argument('--neg', action='append', default=[], help='I:Q  explicit negated form of case I (push_neg)')
    ap.add_argument('--extra', action='append', default=[], help='C:STMT[::PROOF] extra conjunct for child C')
    ap.add_argument('--glue', choices=['dsimp', 'intro'])
    ap.add_argument('--keep-inner', action='store_true', help='with --maxlen: keep an inner `(w.length ≤ N → …)` bound')
    ap.add_argument('--out')
    ap.add_argument('--force', action='store_true')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--alone', action='store_true', help='compile every child in its own file')
    a = ap.parse_args()
    try:
        if a.cmd == 'mine':
            return mine()
        if a.cmd == 'check':
            return 0 if table(check_dir(a.target, alone=a.alone)) else 1
        if a.cmd == 'repro':
            return 0 if repro(a.target, a.check) else 1
        t = load_task(a.target)
        if a.cmd == 'suggest':
            return suggest(t)
        if not a.case:
            raise CutError('give at least one --case (see: cutgen.py suggest %s)' % a.target)
        negs = {int(x.split(':', 1)[0]): x.split(':', 1)[1] for x in a.neg}
        extras = {}
        for x in a.extra:
            c, s = x.split(':', 1)
            st, _, pr = s.partition('::')
            extras[int(c)] = (st, pr or None)
        ml = [int(x) for x in a.maxlen.split(',')] if a.maxlen else None
        res = build(t, a.case, a.mode, ml, a.lenpos, a.at, negs, extras, a.glue, a.keep_inner)
        out = a.out or os.path.join(OGR, 'split_' + t['id'][:12])
        write_out(t, res, out, a.force)
        print('wrote %s/{Split.lean,split.json,Children.lean}: %d children, glue=%s' % (out, len(res['children']),
                                                                                       res['glue']))
        rows = rule_checks(t, res['children'], res['lead'])
        if a.check:
            rows = check_dir(out, t, a.alone, res['lead'])
        ok = table(rows)
        print('hand in (worker, after PASS):  og add %s --split %s/split.json' % (t['id'], out))
        return 0 if ok else 1
    except CutError as e:
        print('cutgen: ' + str(e), file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main() or 0)
