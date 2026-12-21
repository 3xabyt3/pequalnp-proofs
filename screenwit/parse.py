"""screenwit.parse: Lean screen-layout statement text -> spec dict (or raises Unsupported).
Only whitelisted building blocks are accepted (normalized text must match a known form)."""
import re, json, sys

class Unsupported(Exception): pass

def extract_statement(text):
    """Accept: raw statement, a .lean file (theorem X : STMT := by ...), a pack.json, or og show output."""
    t = text
    if t.lstrip().startswith('{'):
        d = json.loads(t)
        w = d.get('write')
        if isinstance(w, str):
            import ast
            w = ast.literal_eval(w)
        st = w['statement']
        if isinstance(st, dict): st = st.get('text', '')
        return st, w.get('theorem')
    m = re.search(r'begins: the formal statement of this task[^\n]*\n(.*?)\n--- outside text \w+ ends', t, re.S)
    if m: return m.group(1), None
    m = re.search(r'(?:theorem|lemma)\s+(\S+)\s*:\s*(.*?):=\s*by', t, re.S)
    if m: return m.group(2), m.group(1)
    m = re.search(r'example\s*:\s*(.*?):=\s*by', t, re.S)
    if m: return m.group(1), None
    return t, None

def nz(s):
    return re.sub(r'\s+', '', s)

def top_split(s, sep):
    """split s at top-level occurrences of sep (outside (), [], {})"""
    out, depth, cur, i = [], 0, '', 0
    while i < len(s):
        ch = s[i]
        if ch in '([{': depth += 1
        elif ch in ')]}': depth -= 1
        if depth == 0 and s.startswith(sep, i):
            out.append(cur); cur = ''; i += len(sep); continue
        cur += ch; i += 1
    out.append(cur)
    return out

def strip_parens(s):
    s = s.strip()
    while s.startswith('(') and s.endswith(')'):
        d = 0; ok = True
        for i, ch in enumerate(s):
            if ch == '(': d += 1
            elif ch == ')': d -= 1
            if d == 0 and i < len(s) - 1: ok = False; break
        if not ok: break
        s = s[1:-1].strip()
    return s

def split_lets(stmt):
    """returns (dict name->(binder, value), body).  let NAME [args] := VALUE  separated by newlines/';'."""
    s = strip_parens(stmt.strip())
    lets = {}; order = []
    while True:
        m = re.match(r'let\s+([^\s:=]+)\s*(:[^=]*?)?:=', s)
        if m and m.group(2): lets_typed = True
        if not m: break
        name = m.group(1)
        rest = s[m.end():]
        # value runs until next top-level '\nlet ' or ';' followed by let / body start
        depth = 0; i = 0; end = None
        while i < len(rest):
            ch = rest[i]
            if ch in '([{': depth += 1
            elif ch in ')]}': depth -= 1
            if depth == 0:
                if ch == ';': end = i; nxt = i + 1; break
                if ch == '\n':
                    j = i + 1
                    if j < len(rest) and not rest[j].isspace():
                        end = i; nxt = j; break
            i += 1
        if end is None: raise Unsupported('let without body')
        lets[name] = rest[:end].strip(); order.append(name)
        s = rest[nxt:].strip()
    return lets, order, s

# ---- canonical building blocks (normalized: whitespace removed, aliases expanded) ----
FIT_RP = nz("""fun (A : L → M) (r p : I → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)""")
FIT_PS = nz("""fun (A : L → M) (p s : I → Bool) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ((A (some c,true)).det = 0 ↔ s c = true) ∧
    ∃ (a b : V) (h : ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + a i * b j ∧
      A (some c,true) i j = A (some c,false) i j +
        (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j)""")
RUNS = [nz("fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x"),
        nz("fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x"),
        nz("fun (A : L → M) (x : V) (w : List L) => w.foldl (fun y e => (A e).mulVec y) x"),
        nz("fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e => act (A e) t) x"),
        nz("fun (A : L → M) (z : V) (w : List L) => w.foldl (fun x e => (A e).mulVec x) z")]
OUTS = [nz("fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i"),
        nz("fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i")]
SCORES = [nz("fun (m : M) (u v : V) => ∑ i : I, ∑ j : I, m i j * u i * v j"),
          nz("fun (C : M) (u v : V) => ∑ i : I, ∑ j : I, C i j * u i * v j")]
ACT = nz("fun (m : M) (v : V) (i : I) => ∑ j, m i j * v j")
CLEANS = {nz("fun (w : List L) (c : I) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c"): 'wc',
          nz("fun (c : I) (w : List L) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c"): 'cw'}
BASIC = {'I': ['Fin3', 'I'], 'V': ['I→ℤ'], 'M': ['I→I→ℤ', 'MatrixIIℤ', 'I→V'], 'L': ['OptionI×Bool', 'Option(I)×Bool'],
         'R': ['L→M'], 'W': ['ListL'], 'K': ['fun(c:I)=>((somec,false):L)', 'funi:I=>(somei,false)', 'func:I↦(somec,false)'],
         'D': ['fun(c:I)=>((somec,true):L)', 'funi:I=>(somei,true)', 'func:I↦(somec,true)'],
         'N': ['(none,false)'], 'J': ['(none,true)']}

def canon(s, lets):
    s = nz(s)
    s = s.replace('Fin3', 'I').replace('↦', '=>')
    for _ in range(2):
        if 'R' in lets: s = re.sub(r'(?<=[:(])R(?=[)])', '(L→M)', s).replace(':(L→M))', ':L→M)')
        if 'W' in lets: s = s.replace(':W)', ':ListL)')
        if 'K' in lets: s = re.sub(r'A\(K(\w)\)', r'A(some\1,false)', s)
        if 'D' in lets: s = re.sub(r'A\(D(\w)\)', r'A(some\1,true)', s)
        if 'J' in lets: s = s.replace('AJi', 'A(none,true)i')
        if 'N' in lets: s = s.replace('ANi', 'A(none,false)i')
    s = s.replace('∀c:I,', '∀c,')
    return s

def parse(stmt):
    lets, order, body = split_lets(stmt)
    spec = {'score': None, 'rev': None, 'sides': {}, 'extras': [], 'detpat': {}, 'minor': {}}
    alias = {}; macros = {}
    for name in order:
        v = lets[name]; cv = canon(v, lets)
        if name in ('K', 'D'):
            mk = re.fullmatch(r'fun\(?(\w+):I\)?=>\(*\(some\1,(false|true)\)(?::L\))?\)*', cv)
            if mk and (mk.group(2) == 'false') == (name == 'K'): continue
            raise Unsupported(f'let {name} := {v[:60]}')
        if name in ('N', 'J'):
            mk = re.fullmatch(r'\(*none,(false|true)\)*', cv)
            if mk and (mk.group(1) == 'false') == (name == 'N'): continue
        if name in BASIC:
            if cv in [b.replace('Fin3', 'I') for b in BASIC[name]] or cv in BASIC[name]: continue
            raise Unsupported(f'let {name} := {v[:60]}')
        if cv == FIT_RP: alias[name] = 'fitrp'
        elif cv == FIT_PS: alias[name] = 'fitps'
        elif cv in RUNS: alias[name] = 'run'
        elif cv in OUTS: alias[name] = 'out'
        elif cv in SCORES: alias[name] = 'score'
        elif cv == ACT: alias[name] = 'act'
        elif cv in CLEANS: alias[name] = 'clean_' + CLEANS[cv]
        else:
            if re.match(r'fun\b', v.strip()):
                macros[name] = parse_macro(v); continue
            raise Unsupported(f'let {name}: unknown definition {nz(v)[:120]}')
    spec['_alias'] = {k: (v if isinstance(v, str) else 'test') for k, v in alias.items()}
    tests = {}
    b = strip_parens(expand(body.strip(), macros))
    m = re.match(r'¬\s*∃\s*(.*?),\s*\n?', b, re.S)
    if not m: raise Unsupported('body is not ¬ ∃ ...')
    # binders
    binders = nz(m.group(1)).replace('Fin3', 'I')
    if binders == '(AB:L→M)(xy:V)(PQ:I→Fin2→V)': spec['score'] = 'p2'
    elif binders in ('(AB:L→M)(xy:V)(C:I→M)',): spec['score'] = 'full'
    else: raise Unsupported('binders ' + binders)
    rest = b[m.end():]
    parts = top_split(rest, '∧'); conj = []
    for i, p in enumerate(parts):   # a binder (∀/∃) conjunct extends to the end
        if p.strip().startswith(('∀', '∃')):
            conj.append('∧'.join(parts[i:]).strip()); break
        conj.append(strip_parens(p))
    spec['conj'] = [conj_tree(c, alias, tests, spec) for c in conj]
    if not any(k['kind'] == 'words' for k in flat(spec['conj'])): raise Unsupported('no word condition')
    for s in 'AB':
        if s not in spec['sides']: raise Unsupported('no fit for side ' + s)
    return spec

def parse_macro(v):
    v = v.strip()[3:].strip()
    i = v.index('=>')
    binders, body = v[:i], v[i + 2:]
    names = []
    if '(' not in binders and ':' in binders: binders = binders.split(':')[0]
    for grp in re.findall(r'\(([^()]*)\)|([^\s()]+)', binders):
        if grp[0]: names += grp[0].split(':')[0].split()
        elif grp[1]: names.append(grp[1])
    return names, body.strip()

ATOM = re.compile(r"\s*(!\[|\(|[\w.'!]+)")
def _take_atom(s, i):
    m = ATOM.match(s, i)
    if not m: return None
    j = m.end(); tok = m.group(1)
    if tok in ('![', '('):
        depth = 1; k = j
        while k < len(s) and depth:
            if s[k] in '([': depth += 1
            elif s[k] in ')]': depth -= 1
            k += 1
        return s[m.start(1):k], k
    if tok in ('fun', 'let', 'if', 'then', 'else', '∀', '∃'): return None
    return tok, j

def expand(s, macros, depth=0):
    if depth > 8: raise Unsupported('macro depth')
    changed = True
    while changed:
        changed = False
        for name, (params, body) in macros.items():
            for m in re.finditer(r'(?<![\w.])' + re.escape(name) + r'(?![\w.])', s):
                i = m.end(); args = []
                while len(args) < len(params):
                    t = _take_atom(s, i)
                    if t is None: break
                    args.append(t[0]); i = t[1]
                if len(args) < len(params): continue
                rep = body
                # simultaneous substitution
                ph = {p: '\x00%d\x00' % k for k, p in enumerate(params)}
                for p in params: rep = re.sub(r'(?<![\w.])' + re.escape(p) + r"(?![\w'])", ph[p], rep)
                for p, a in zip(params, args): rep = rep.replace(ph[p], a if re.fullmatch(r"[\w.']+|!\[.*\]|\(.*\)", a, re.S) else '(' + a + ')')
                s = s[:m.start()] + '(' + rep + ')' + s[i:]
                changed = True; break
            if changed: break
    return s

def parse_test(t):
    """t: normalized body of test w. returns dict(maxblank, maxlen, len3noblank)"""
    parts = top_split(t, '∧')
    out = {'maxblank': None, 'maxlen': None, 'l3nb': False}
    for p in parts:
        p = strip_parens(p)
        if p in ('(w.filterfune=>e.1.isNone).length≤1', '(w.filter(fune:L=>e.1.isNone)).length≤1'):
            out['maxblank'] = 1
        elif re.fullmatch(r'w\.length≤(\d+)', p):
            out['maxlen'] = int(re.fullmatch(r'w\.length≤(\d+)', p).group(1))
        elif p == '(w.length≤2∨(w.length=3∧∀a∈w,a.1≠none))' or p == 'w.length≤2∨(w.length=3∧∀a∈w,a.1≠none)':
            out['maxlen'] = 3; out['l3nb'] = True
        else:
            raise Unsupported('test part ' + p)
    return out

def flat(cs):
    for c in cs:
        if c['kind'] == 'and': yield from flat(c['ch'])
        else: yield c

def conj_tree(c, alias, tests, spec):
    c = strip_parens(c)
    if not c.startswith(('∀', '∃', '¬')):
        parts = top_split(c, '∧')
        if len(parts) > 1:
            ch = []
            for i, p in enumerate(parts):
                if p.strip().startswith(('∀', '∃')):
                    ch.append(conj_tree('∧'.join(parts[i:]), alias, tests, spec)); break
                ch.append(conj_tree(p, alias, tests, spec))
            return {'kind': 'and', 'ch': ch}
    return parse_conj(c, alias, tests, spec)

def parse_conj(c, alias, tests, spec):
    n = nz(c)
    fa = {k for k, v in alias.items() if v in ('fitrp', 'fitps')}
    m = re.fullmatch(r'(\w+)([AB])!\[([^\]]*)\]!\[([^\]]*)\]', n)
    if m and m.group(1) in fa:
        kind = alias[m.group(1)]; side = m.group(2)
        a1 = m.group(3).split(','); a2 = m.group(4).split(',')
        if kind == 'fitrp':
            r = [int(z) for z in a1]; p = [int(z) for z in a2]
            if any(z > 2 for z in r + p): raise Unsupported('r/p > 2')
            spec['sides'][side] = {'r': r, 'p': p, 'fit': 'rp'}
        else:
            pb = [z == 'true' for z in a1]; sb = [z == 'true' for z in a2]
            spec['sides'][side] = {'r': [1, 1, 1], 'p': [1 if z else 0 for z in pb], 'fit': 'ps', 'pb': pb}
            spec['detpat'][side] = ''.join('T' if z else 'F' for z in sb)
        return {'kind': 'fit', 'side': side, 'fitkind': kind, 'name': m.group(1), 'text': c}
    m = re.fullmatch(r'([xy])(\d)=0', n)
    if m: spec['extras'].append(('vec', m.group(1), int(m.group(2)), 'z')); return {'kind': 'vec', 'text': c}
    m = re.fullmatch(r'([xy])(\d)≠0', n)
    if m: spec['extras'].append(('vec', m.group(1), int(m.group(2)), 'nz')); return {'kind': 'vec', 'text': c}
    m = re.fullmatch(r'∀ij,([AB])\(none,false\)ij=0', n)
    if m: spec['extras'].append(('N', m.group(1), 'z')); return {'kind': 'N0', 'side': m.group(1), 'text': c}
    m = re.fullmatch(r'¬\(∀ij,([AB])\(none,false\)ij=0\)', n)
    if m: spec['extras'].append(('N', m.group(1), 'nz')); return {'kind': 'Nnz', 'side': m.group(1), 'text': c}
    m = re.fullmatch(r'¬?\(?([AB])\(none,true\)(=|≠)\1\(none,false\)\)?', n)
    if m:
        neg = n.startswith('¬'); eq = (m.group(2) == '=') != neg
        spec['extras'].append(('T', m.group(1), 'z' if eq else 'nz')); return {'kind': 'T', 'side': m.group(1), 'text': c}
    m = re.fullmatch(r'¬\(?([AB])\(none,false\)=0\)?', n)
    if m: spec['extras'].append(('N', m.group(1), 'nz')); return {'kind': 'Nnz', 'side': m.group(1), 'text': c}
    m = re.fullmatch(r'\(?([AB])\(none,false\)=0\)?', n)
    if m: spec['extras'].append(('N', m.group(1), 'z')); return {'kind': 'N0', 'side': m.group(1), 'text': c}
    m = re.fullmatch(r'\(([AB])\((none|somec?\d?),(true|false)\)\)\.det(=|≠)0', n)
    if m and m.group(2) == 'none':
        spec['extras'].append(('det', m.group(1), m.group(3) == 'true', 'z' if m.group(4) == '=' else 'nz')); return {'kind': 'det', 'text': c}
    m = re.fullmatch(r'∀c,∃ikjl,([AB])\((?:Dc|\(somec,true\))\)ij\*\1\((?:Dc|\(somec,true\))\)kl≠\1\((?:Dc|\(somec,true\))\)il\*\1\((?:Dc|\(somec,true\))\)kj', n)
    if m: spec['minor'][m.group(1)] = [0, 1, 2]; return {'kind': 'minor', 'side': m.group(1), 'text': c}
    m = re.fullmatch(r'¬\(?([xy])(\d)=0\)?', n)
    if m: spec['extras'].append(('vec', m.group(1), int(m.group(2)), 'nz')); return {'kind': 'vec', 'text': c}
    m = re.fullmatch(r'¬\(?([xy])=0\)?', n)
    if m: return {'kind': 'vecnz', 'v': m.group(1), 'text': c}
    m = re.fullmatch(r'¬\(x=0∨y=0\)', n)
    if m: return {'kind': 'vecnz2', 'text': c}
    m = re.fullmatch(r'∃ij,([AB])\(none,false\)ij≠0', n)
    if m: spec['extras'].append(('N', m.group(1), 'nz')); return {'kind': 'Nnz', 'side': m.group(1), 'text': c}
    m = re.fullmatch(r'∃ij,([AB])\(none,true\)ij≠\1\(none,false\)ij', n)
    if m: spec['extras'].append(('T', m.group(1), 'nz')); return {'kind': 'T', 'side': m.group(1), 'text': c}
    m = re.fullmatch(r'∀w(?::(?:ListL|W))?,(.*)', n)
    if m: return parse_words(m.group(1), alias, tests, spec, c)
    raise Unsupported('conjunct ' + n[:150])

def parse_words(n, alias, tests, spec, orig):
    hyp = {'maxblank': None, 'maxlen': None, 'l3nb': False}
    s = n
    while True:
        if s.startswith('('):
            d = 0
            for k, ch in enumerate(s):
                if ch == '(': d += 1
                elif ch == ')': d -= 1
                if d == 0: break
            if s[k + 1:k + 2] == '→':
                for kk, v in parse_test(strip_parens(s[:k + 1])).items():
                    if v: hyp[kk] = v
                s = s[k + 2:]; continue
        mm = re.match(r'\(w\.filterfune=>e\.1\.isNone\)\.length≤1→', s)
        if mm: hyp['maxblank'] = 1; s = s[mm.end():]; continue
        mm = re.match(r'w\.length≤(\d+)→', s)
        if mm: hyp['maxlen'] = int(mm.group(1)); s = s[mm.end():]; continue
        break
    mm = re.match(r'∀c:I,', s) or re.match(r'∀c,', s) or re.match(r'∀c:Fin3,', s)
    if not mm: raise Unsupported('words: no ∀ c: ' + s[:80])
    s = s[mm.end():]
    # local lets
    loc = {}
    while True:
        mm = re.match(r'let(\w+):=', s)
        if not mm: break
        name = mm.group(1); r = s[mm.end():]
        # value ends at next 'let' (no separator after nz) -- find by trying known forms
        for form, kind in [('∀e∈w,e.2=true∨e.1=somec', 'clean'),
                           ]:
            if r.startswith(form): loc[name] = ('clean', None); s = r[len(form):]; break
        else:
            z, s2 = take_score(r, alias, spec)
            loc[name] = ('z', z); s = s2
    zname = [k for k, v in loc.items() if v[0] == 'z']
    cname = [k for k, v in loc.items() if v[0] == 'clean']
    # inline forms
    cleanpat = '(?:' + '|'.join([re.escape(k) for k in cname] + [re.escape('∀e∈w,e.2=true∨e.1=somec'), re.escape('(∀e∈w,e.2=true∨e.1=somec)')]
                               + [re.escape(k) + 'wc' for k, v in alias.items() if v == 'clean_wc']
                               + [re.escape(k) + 'cw' for k, v in alias.items() if v == 'clean_cw']) + ')'
    if not zname:
        # inline score: (SCORE≠0↔clean)
        mm = re.fullmatch(r'\((.*)≠0↔(.*)\)', s)
        if not mm: raise Unsupported('words: inline form ' + s[:100])
        z, tail = take_score(mm.group(1), alias, spec)
        if tail: raise Unsupported('score tail ' + tail)
        if not re.fullmatch(cleanpat, mm.group(2)): raise Unsupported('clean ' + mm.group(2))
        rej = acc = None; form = 'iff'
    else:
        zp = re.escape(zname[0])
        mm = re.fullmatch(r'\(' + zp + r'≠0↔' + cleanpat + r'\)', s)
        if mm: rej = acc = None; form = 'iff'
        else:
            mm = re.fullmatch(r'\((?:w\.length≤(\d+)→)?¬' + cleanpat + '→' + zp + r'=0\)∧\((?:w\.length≤(\d+)→)?' + cleanpat + '→' + zp + r'≠0\)', s)
            if not mm: raise Unsupported('words: conclusion ' + s[:120])
            rej = int(mm.group(1)) if mm.group(1) else None
            acc = int(mm.group(2)) if mm.group(2) else None
            form = 'split'
    if hyp['maxblank'] != 1: raise Unsupported('word hyp without ≤1 blank')
    L = hyp['maxlen']
    def eff(x):
        if x is None: return L
        if L is None: return x
        return min(x, L)
    spec['words'] = {'rej': eff(rej), 'acc': eff(acc), 'l3nb': hyp['l3nb'], 'hyp_maxlen': L, 'form': form}
    return {'kind': 'words', 'text': orig, 'hyp': hyp, 'form': form}

def take_score(r, alias, spec):
    """parse a score expression at the start of r; returns (desc, rest)"""
    outs = [k for k, v in alias.items() if v == 'out']; runs = [k for k, v in alias.items() if v == 'run']
    scs = [k for k, v in alias.items() if v == 'score']
    for o in outs:
        for ru in runs:
            for rev in ('', '.reverse'):
                f = f'∑k:Fin2,{o}Pc({ru}Axw)k*{o}Qc({ru}Byw{rev})k'
                for g in (f, '(' + f + ')'):
                    if r.startswith(g):
                        if spec['score'] != 'p2': raise Unsupported('P/Q score with C binder')
                        spec['rev'] = (rev != ''); return 'p2', r[len(g):]
    for sc in scs:
        for ru in runs:
            for rev in ('', '.reverse'):
                f = f'{sc}(Cc)({ru}Axw)({ru}Byw{rev})'
                if r.startswith(f):
                    spec['rev'] = (rev != ''); return 'full', r[len(f):]
    for ru in runs:
        for rev in ('', '.reverse'):
            f = f'∑i:I,∑j:I,Ccij*{ru}Axwi*{ru}Byw{rev}j'
            for g in (f, '(' + f + ')'):
                if r.startswith(g):
                    spec['rev'] = (rev != ''); return 'full', r[len(g):]
    raise Unsupported('score ' + r[:100])

def parse_text(text):
    st, thm = extract_statement(text)
    spec = parse(st)
    spec['statement'] = st
    spec['theorem'] = thm
    return spec

if __name__ == '__main__':
    sp = parse_text(open(sys.argv[1]).read())
    sp.pop('statement')
    print(json.dumps({k: v for k, v in sp.items() if k != 'conj'}, indent=1))
