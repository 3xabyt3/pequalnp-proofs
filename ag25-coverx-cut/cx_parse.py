"""cx_parse.py — parse an AG25 'P B R' cover_exclusion statement (coverx_cut; python3 -I).

Shape (179 of the cover_exclusion kb statements, 2026-12-20; P identical up to the mask):
  let M … let z … let a … let s : Fin 6 → … := ![pins] … let box … let avoid … let P := fun B R => … (mask) …
  [extra lets]
  ¬ ∃ B R, <conjuncts, one of them P B R>
P fixes B (mask), a, the 6 pins (slot k = Fin.ofNat 12 k contains pin k), 12 closed slots, cover of all zeros and
row/column degree >= 3 over L = a :: box B :: boxes of R.

Recognised conjuncts (used by the LP); everything else is DROPPED (a sound relaxation, listed in spec['dropped']):
  P B R | (R t).card {=,≤,<,≥} n, n ≤ (R t).card, ¬ … | n ≤ (R t).card * (box (R t)).2.card (area), ¬ … |
  (r : Fin 25) ∈ R t, ∉, ¬ (… ∈ …) (row membership, e.g. coverx children) | R t = {..} |
  (∃ t, R t ∈ F) with let F : List (Finset (Fin 25)) := [{..}, a.1, …] | B = {..}, (r : Fin 25) ∈ B / ∉ B (checked) |
  parenthesised conjunctions of the above.
Pieces after a top-level let/∃/∀ in the body are in its scope: only P B R is taken from them.
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
import ag25 as g  # noqa: E402


class NotShape(Exception):
    pass


P_TMPL = """let P := fun (B : Finset (Fin 25)) (R : Fin 12 → Finset (Fin 25)) =>
  let b := box B
  let L := a :: b :: List.ofFn (fun t => box (R t))
  B.card = 4 ∧ (B ∩ a.1).card = 2 ∧ 12 ≤ b.2.card ∧ avoid b ∧
  (∑ i ∈ B, 2^i.val : ℕ) = @MASK@ ∧
  (∀ k, let r := box (R (Fin.ofNat 12 k.val)); (s k).1 ∈ r.1 ∧ (s k).2 ∈ r.2) ∧
  ((∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2) ∧
  (∀ r ∈ L, r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2) ∧
  (∀ i : Fin 25, 3 ≤ L.countP (fun r => i ∈ r.1)) ∧
  (∀ j : Fin 30, 3 ≤ L.countP (fun r => j ∈ r.2))"""
FIXED = {
    'z': 'let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false',
    'box': 'let box := fun S : Finset (Fin 25) => (S, Finset.univ.filter (fun j => ∀ i ∈ S, z i j))',
    'avoid': 'let avoid := fun b : Finset (Fin 25) × Finset (Fin 30) => ∀ k, ¬((s k).1 ∈ b.1 ∧ (s k).2 ∈ b.2)',
}
NSLOT, DEG = 12, 3


def ws(x):
    return ' '.join(x.split())


def read_main(path):
    """(theorem name, statement text) from a Main.lean ('theorem N : <stmt> := by\\n  sorry')."""
    t = open(path).read()
    m = re.search(r'theorem\s+(\S+)\s*:\s*', t)
    if not m:
        raise NotShape('no theorem')
    rest = t[m.end():]
    k = rest.rfind(':= by')
    if k < 0:
        raise NotShape('no := by')
    return m.group(1), rest[:k].rstrip()


def split_lets(stmt):
    """(lead, [(name, text)], final): lead = every top-level let line (+ continuation lines) incl. trailing newline."""
    lines = stmt.split('\n')
    lets, i = [], 0
    while i < len(lines) and lines[i].startswith('let '):
        j = i + 1
        while j < len(lines) and lines[j].startswith(' '):
            j += 1
        nm = re.match(r'let (\w+)', lines[i]).group(1)
        lets.append((nm, '\n'.join(lines[i:j])))
        i = j
    if i == len(lines):
        raise NotShape('no final statement')
    lead = '\n'.join(lines[:i]) + '\n'
    return lead, lets, '\n'.join(lines[i:])


def setlist(txt):
    return [int(x) for x in txt.split(',') if x.strip()]


def split_top(s, sep=' ∧ '):
    """split at depth 0 on sep"""
    out, d, cur, i = [], 0, '', 0
    while i < len(s):
        c = s[i]
        if c in '([{⟨':
            d += 1
        elif c in ')]}⟩':
            d -= 1
        if d == 0 and s.startswith(sep, i):
            out.append(cur); cur = ''; i += len(sep); continue
        cur += c; i += 1
    out.append(cur)
    return [x.strip() for x in out]


def strip_par(s):
    s = s.strip()
    while s.startswith('(') and s.endswith(')'):
        d = 0
        for k, c in enumerate(s):
            d += c == '('
            d -= c == ')'
            if d == 0 and k < len(s) - 1:
                return s
        s = s[1:-1].strip()
    return s


CMP = {'=': lambda x, n: x == n, '≤': lambda x, n: x <= n, '<': lambda x, n: x < n,
       '≥': lambda x, n: x >= n, '>': lambda x, n: x > n}
FLIP = {'=': '=', '≤': '≥', '<': '>', '≥': '≤', '>': '<'}


def parse_atom(p, spec):
    """returns a list of slot conditions [(t, kind, op, n, neg)] / ('F', name) / ('P',) / ('Bok',) or None (unrecognised)"""
    neg = False
    q = strip_par(p)
    m = re.fullmatch(r'¬\s*(.*)', q, re.S)
    if m:
        neg, q = True, strip_par(m.group(1))
    if q == 'P B R' and not neg:
        return [('P',)]
    m = re.fullmatch(r'∃ t(?: : Fin 12)?, (?:(\d+) ≤ t\.val ∧ )?R t = \{([\d,]*)\}', q)
    if m and not neg:   # one-set F (27327a444ee6): '∃ t : Fin 12, 6 ≤ t.val ∧ R t = {..}'; the t >= n part is relaxed
        nm = '__F' + str(len(spec['flists']))
        spec['flists'][nm] = [g.mk(setlist(m.group(2)))]
        if m.group(1) and int(m.group(1)) > 0 and spec['F'] is None:   # relaxed: listed as dropped (LOW exits 4)
            spec['dropped'].append(f'{ws(p)} [only ∃ t, R t = .. used]')
        return [('F', nm)]
    if '∧' in q and not neg:
        parts = split_top(q)
        if len(parts) > 1:
            out = []
            for x in parts:
                r = parse_atom(x, spec)
                if r is None:
                    return None
                out += r
            return out
    card = r'\(R (\d+)\)\.card'
    area = r'\(R (\d+)\)\.card \* \(box \(R \1\)\)\.2\.card'
    for kind, pat in (('area', area), ('card', card)):
        m = re.fullmatch(pat + r' (=|≤|<|≥|>) (\d+)', q)
        if m:
            return [(int(m.group(1)), kind, m.group(2), int(m.group(3)), neg)]
        m = re.fullmatch(r'(\d+) (=|≤|<|≥|>) ' + pat, q)
        if m:
            return [(int(m.group(3)), kind, FLIP[m.group(2)], int(m.group(1)), neg)]
    m = re.fullmatch(r'\((\d+) ?: ?Fin 25\) (∈|∉) R (\d+)', q)
    if m:
        return [(int(m.group(3)), 'row', 'in', int(m.group(1)), neg != (m.group(2) == '∉'))]
    m = re.fullmatch(r'R (\d+) = \{([\d,]*)\}', q)
    if m and not neg:
        return [(int(m.group(1)), 'eq', '=', g.mk(setlist(m.group(2))), False)]
    m = re.fullmatch(r'∃ t, R t ∈ (\w+)', q)
    if m and not neg and m.group(1) in spec['flists']:
        return [('F', m.group(1))]
    m = re.fullmatch(r'B = \{([\d,]*)\}', q)
    if m and not neg:
        return [('B', g.mk(setlist(m.group(1))) == spec['Bmask'])]
    m = re.fullmatch(r'\((\d+) ?: ?Fin 25\) (∈|∉) B', q)
    if m:
        inb = bool(spec['Bmask'] >> int(m.group(1)) & 1)
        want = (m.group(2) == '∈') != neg
        return [('B', inb == want)]
    return None


def parse(main):
    """the 'P B R' form (parse_pbr); when that fails, the fixed-B forms (parse_fixed, 2026-12-20)"""
    name, stmt = read_main(main)
    try:
        return parse_pbr(name, stmt)
    except NotShape as e0:
        try:
            return parse_fixed(name, stmt)
        except NotShape as e1:
            raise NotShape(f'{e0} | fixed-B form: {e1}')


def parse_pbr(name, stmt):
    lead, lets, final = split_lets(stmt)
    L = dict(lets)
    need = ['M', 'z', 'a', 's', 'box', 'avoid', 'P']
    if [n for n, _ in lets][:7] != need:
        raise NotShape('lets are not M z a s box avoid P …')
    m = re.fullmatch(r'let M : List ℕ := \[([\d,]+)\]', L['M'])
    if not m or setlist(m.group(1)) != g.M:
        raise NotShape('M differs from the AG25 table')
    for k, v in FIXED.items():
        if L[k].replace('↦', '=>') != v:   # '↦' is Lean notation for '=>' (27327a444ee6)
            raise NotShape(f'let {k} differs')
    m = re.fullmatch(r'let a : Finset \(Fin 25\) × Finset \(Fin 30\) := \(\{([\d,]+)\}, \{([\d,]+)\}\)', L['a'])
    if not m:
        raise NotShape('let a')
    a = (g.mk(setlist(m.group(1))), g.mk(setlist(m.group(2))))
    if not g.is_max(a):
        raise NotShape('a is not a maximal block (statement vacuous?)')
    m = re.fullmatch(r'let s : Fin (\d+) → Fin 25 × Fin 30 := !\[([\d,() ]+)\]', L['s'])
    if not m:
        raise NotShape('let s')
    pins = [tuple(map(int, x)) for x in re.findall(r'\((\d+),\s*(\d+)\)', m.group(2))]
    if len(pins) != int(m.group(1)) or len(pins) > NSLOT:
        raise NotShape('pins')
    m = re.fullmatch(re.escape(P_TMPL).replace(re.escape('@MASK@'), r'(\d+)'), L['P'].replace('↦', '=>'))
    if not m:
        raise NotShape('let P differs from the cover template')
    Bmask = int(m.group(1))
    if Bmask >> 25:
        raise NotShape('mask')
    spec = {'name': name, 'stmt': stmt, 'lead': lead, 'final': final, 'lets': [n for n, _ in lets],
            'a': a, 'pins': pins, 'Bmask': Bmask, 'nslot': NSLOT, 'deg': DEG, 'flists': {}, 'dropped': [],
            'slot': {}, 'F': None, 'vacuous': None}
    for n, txt in lets[7:]:
        m = re.fullmatch(r'let (\w+) : List \(Finset \(Fin 25\)\) := \[(.*)\]', txt, re.S)
        if m:
            els = []
            for e in split_top(m.group(2), ','):
                e = e.strip()
                if e == 'a.1':
                    els.append(a[0])
                elif re.fullmatch(r'\{[\d,]*\}', e):
                    els.append(g.mk(setlist(e[1:-1])))
                else:
                    els = None; break
            if els is not None:
                spec['flists'][n] = els
    # B (fixed by the mask): P's own conditions on B
    B = Bmask; b = g.box(B)
    bad = []
    if g.pc(B) != 4: bad.append('|B| != 4')
    if g.pc(B & a[0]) != 2: bad.append('|B ∩ a.1| != 2')
    if g.pc(b[1]) < 12: bad.append('box B has < 12 columns')
    if any(b[0] >> i & 1 and b[1] >> j & 1 for i, j in pins): bad.append('box B meets a pin')
    if not g.is_max((B, g.cols(B))): bad.append('B not closed')
    if bad:
        spec['vacuous'] = 'mask ' + str(Bmask) + ': ' + ', '.join(bad)
    spec['b'] = (B, g.cols(B))
    # final: ¬ ∃ B R, body
    fm = re.match(r'¬ ∃ B R,\s*', final)
    if not fm:
        raise NotShape('final statement is not ¬ ∃ B R, …')
    body = ws(final[fm.end():])
    spec['body_raw'] = final[fm.end():]
    pieces = split_top(body)
    seenP, scoped = False, False
    for p in pieces:
        if scoped or re.match(r'(let |∃|∀|fun )', p):
            if scoped and strip_par(p) == 'P B R':
                seenP = True; continue
            scoped = True
            spec['dropped'].append(p); continue
        r = parse_atom(p, spec)
        if r is None:
            spec['dropped'].append(p); continue
        for c in r:
            if c[0] == 'P':
                seenP = True
            elif c[0] == 'F':
                if spec['F'] is not None:
                    spec['dropped'].append(p)
                else:
                    spec['F'] = c[1]
            elif c[0] == 'B':
                if not c[1]:
                    spec['vacuous'] = f'B condition {p!r} contradicts the mask'
            else:
                t = c[0]
                if not 0 <= t < NSLOT:
                    raise NotShape(f'slot {t}')
                spec['slot'].setdefault(t, []).append(c[1:])
    if not seenP:
        raise NotShape('no top-level P B R conjunct')
    return spec


# ------------------------------------------------------------------ fixed-B forms (2026-12-20, parsewide) ----------
# The same cover system as 'P B R' with B FIXED (no ∃ B, no P): the slots R : Fin 12 → Finset (Fin 25) plus the fixed
# blocks a and box B.  Finals:  nexR  '¬ ∃ R : Fin 12 → Finset (Fin 25), <conjuncts>'   (03649…, 35d5…, 6f84…)
#                               allR  '∀ R [: Fin 12 → Finset (Fin 25)], <hyp> → … → False' (530e…, dc7b… 'base R')
# Let names are free (I/J/D/X type aliases are expanded); every let is recognised by its VALUE.  The LP needs exactly
# what P B R gives it; these CORE conjuncts must all be present (top level, not under a binder):
#   pins   ∀ k, let r := box (R (Fin.ofNat 12 k.val)); (s k).1 ∈ r.1 ∧ (s k).2 ∈ r.2   | ∀ k, H (Fin.ofNat 12 k.val) (s k)
#   closed ∀ r ∈ L, r.1.Nonempty ∧ r.2.Nonempty ∧ [(∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧] (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1)
#            ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2      | ∀ i, (R i).Nonempty ∧ (c (R i)).Nonempty ∧ ∀ p, (∀ j ∈ c (R i), z p j) → p ∈ R i
#   cover  ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2   | ∀ p j, N p j → ∃ i, H i (p,j)   (N = zeros outside a and box B)
#   degree ∀ i : Fin 25, 3 ≤ L.countP (fun r => i ∈ r.1)  and  ∀ j : Fin 30, 3 ≤ L.countP (fun r => j ∈ r.2)
# with L = a :: <box B> :: List.ofFn (fun t => box (R t)) (box B = box {..} | box Bset | (b, c b) | a let of those).
# Slot conditions: the P B R vocabulary on the normalised text, plus unascribed rows '20 ∈ R 4', the row iff
# '∀ i : Fin 12, r ∈ R i ↔ i ∈ ({..} : Finset (Fin 12))' (exact: one row condition per slot) and the cell 'H t (i,j)'
# (only its row i ∈ R t is used; the conjunct is also listed as dropped).  Everything else is DROPPED (sound relaxation).
OPEN, CLOSE = '([{⟨', ')]}⟩'
TYPES = {'Fin 25', 'Fin 30', 'Fin 12', 'Fin 6', 'Finset(Fin 25)', 'Finset(Fin 30)', 'Fin 25×Fin 30'}


def nz(s):
    """normal form for matching: '↦' -> '=>', whitespace runs -> one space, no space next to a non-word character"""
    s = re.sub(r'\s+', ' ', s.replace('↦', '=>')).strip()
    return re.sub(r' (?=\W)|(?<=\W) ', '', s)


def _ind(s, i):
    ls = s.rfind('\n', 0, i) + 1
    line = s[ls:]
    return len(line) - len(line.lstrip(' '))


def _next_ind(s, p):
    """indent of the first non-blank line after the line holding p (-1: none)"""
    q = s.find('\n', p)
    while q >= 0:
        e = s.find('\n', q + 1)
        line = s[q + 1:e if e >= 0 else len(s)]
        if line.strip():
            return len(line) - len(line.lstrip(' '))
        q = e
    return -1


def let_at(s, i):
    """'let NAME [: T] := VALUE' at s[i:] -> (name, type, value, end) or None.  VALUE ends at a depth-0 ';' followed
    by more text on its line or by a line indented <= the let's line, or at such a depth-0 newline."""
    m = re.compile(r'let\s+(\w+)\s*').match(s, i)
    if not m:
        return None
    j, d = m.end(), 0
    while j < len(s) and not (d == 0 and s.startswith(':=', j)):
        d += (s[j] in OPEN) - (s[j] in CLOSE)
        j += 1
    typ = s[m.end():j].strip()
    if j >= len(s) or (typ and not typ.startswith(':')):
        raise NotShape(f'let {m.group(1)}: binders or no :=')
    ind, k, d = _ind(s, i), j + 2, 0
    while k < len(s):
        c = s[k]
        d += (c in OPEN) - (c in CLOSE)
        if d == 0 and c in ';\n':
            e = s.find('\n', k + 1)
            if (c == ';' and s[k + 1:e if e >= 0 else len(s)].strip()) or _next_ind(s, k) <= ind:
                return m.group(1), typ[1:].strip(), s[j + 2:k], k + 1
        k += 1
    raise NotShape(f'let {m.group(1)} has no body')


def depth0(s, chars):
    d = 0
    for c in s:
        d += (c in OPEN) - (c in CLOSE)
        if d == 0 and c in chars:
            return True
    return False


def scan_items(s, sep):
    """top-level items of raw text s separated by depth-0 sep ('∧' or '→'): ('let', (name, type, value)),
    ('atom', text), ('scope', text) — an item starting with a binder (∀ ∃ fun λ) swallows the rest"""
    out, i, n = [], 0, len(s)
    while True:
        while i < n and s[i].isspace():
            i += 1
        if i >= n:
            raise NotShape('empty item')
        lt = let_at(s, i)
        if lt:
            out.append(('let', lt[:3])); i = lt[3]; continue
        if re.match(r'(∀|∃|fun\b|λ)', s[i:]):
            out.append(('scope', s[i:])); return out
        j, d = i, 0
        while j < n and not (d == 0 and s[j] == sep):
            d += (s[j] in OPEN) - (s[j] in CLOSE)
            j += 1
        out.append(('atom', s[i:j]))
        if j >= n:
            return out
        i = j + 1


class _Fixed:
    def __init__(self, name, stmt):
        self.name, self.stmt = name, stmt
        self.lets, self.alias, self.dropped, self.atoms = {}, [], [], []

    def norm(self, t):
        t = nz(t)
        for a, v in self.alias:
            t = re.sub(r'(^|[^\w.])%s(?!\w)' % re.escape(a),
                       lambda m: m.group(1) + ('(' + v + ')' if m.group(1) == ' ' else v), t)
            t = nz(t)
        return t

    def addlet(self, nm, typ, val, raw=None):
        if nm in self.lets:
            raise NotShape(f'let {nm} defined twice')
        self.lets[nm] = (self.norm(typ), self.norm(val), val)
        if self.lets[nm][1] in TYPES:
            self.alias.append((nm, self.lets[nm][1]))

    def conj(self, raw, top=False):
        """flatten a conjunction; leaves -> self.atoms (raw); binder pieces -> dropped"""
        items = scan_items(raw, '∧')
        atoms = [x for k, x in items if k == 'atom']
        if len(items) > 1 and any(depth0(nz(x), '→↔∨') for x in atoms):
            if top:
                raise NotShape('body is not a plain conjunction (depth-0 → ↔ ∨ next to ∧)')
            self.atoms.append(raw); return
        for k, x in items:
            if k == 'let':
                self.addlet(*x)
            elif k == 'scope':   # '… ∧ ∀ x, …': the binder piece is the last conjunct (to the end of s)
                self.atoms.append(x)
            else:
                q = strip_par(x)
                try:
                    sub = scan_items(q, '∧') if q != x.strip() and not q.startswith('¬') else []
                except NotShape:
                    sub = []
                if len(sub) > 1 and not any(k2 == 'let' for k2, _ in sub):
                    self.conj(q)
                else:
                    self.atoms.append(x)

    def role(self, pred):
        return [n for n, (t, v, _) in self.lets.items() if pred(t, v)]

    def one(self, what, pred):
        r = self.role(pred)
        if len(r) != 1:
            raise NotShape(f'{len(r)} lets look like {what}')
        return r[0]


def parse_fixed(name, stmt):
    F = _Fixed(name, stmt)
    i, top = 0, []
    while True:
        while i < len(stmt) and stmt[i].isspace():
            i += 1
        lt = let_at(stmt, i)
        if not lt:
            break
        top.append(lt[0]); F.addlet(*lt[:3]); i = lt[3]
    if not top:
        raise NotShape('no leading lets')
    lead, final = stmt[:i], stmt[i:]
    m = re.match(r'¬\s*∃\s*R\s*:\s*([^,]+),', final)
    if m:
        form, binder, rtype = 'nexR', m.group(0), m.group(1)
    else:
        m = re.match(r'∀\s*R\s*(?::\s*([^,]+))?,', final)
        if not m:
            raise NotShape('final is neither ¬ ∃ R : …, nor ∀ R, …')
        form, binder, rtype = 'allR', m.group(0), m.group(1)
    RT = 'Fin 12→Finset(Fin 25)'
    if rtype is not None and F.norm(rtype) != RT:
        raise NotShape(f'R has type {rtype.strip()}')
    body = final[m.end():]
    concl = None
    if form == 'nexR':
        F.conj(body, top=True)
    else:
        items = scan_items(body, '→')
        if any(depth0(nz(x), '↔') for k, x in items if k == 'atom'):
            raise NotShape('depth-0 ↔ in the ∀ R chain')
        if items[-1][0] == 'atom':
            concl = items.pop()[1]
        for k, x in items:
            if k == 'let':
                F.addlet(*x)
            elif k == 'scope':
                F.dropped.append(ws(x))
            else:
                F.conj(x)
    # expand 'NAME R' where NAME := fun R : Fin 12 → Finset (Fin 25) => …  (dc7b 'base R')
    k = 0
    while k < len(F.atoms):
        q = F.norm(strip_par(F.atoms[k]))
        mm = re.fullmatch(r'(\w+) R', q)
        if mm and mm.group(1) in F.lets:
            raw = F.lets[mm.group(1)][2]
            mf = re.match(r'\s*fun\s+R\s*:\s*([^=]+)=>', raw)
            if mf and F.norm(mf.group(1)) == RT:
                del F.atoms[k]
                n0 = len(F.atoms)
                F.conj(raw[mf.end():])
                F.atoms = F.atoms[:k] + F.atoms[n0:] + F.atoms[k:n0]
                if rtype is None:
                    rtype = RT
                continue
        k += 1
    if rtype is None:
        raise NotShape('∀ R without a type (and no base R : Fin 12 → Finset (Fin 25))')
    L = F.lets
    Mn = F.one('M', lambda t, v: t in ('', 'List ℕ') and v == '[' + ','.join(map(str, g.M)) + ']')
    zf = {f'fun i j=>({Mn}.getD i.val 0).testBit j.val=false', f'fun(i:Fin 25)(j:Fin 30)=>({Mn}.getD i.val 0).testBit j.val=false'}
    zn = F.one('z', lambda t, v: t in ('', 'Fin 25→Fin 30→Prop') and v in zf)
    an = F.one('a', lambda t, v: t in ('', 'Finset(Fin 25)×Finset(Fin 30)') and re.fullmatch(r'\(\{[\d,]+\},\{[\d,]+\}\)', v))
    sn = F.one('s', lambda t, v: (t == '' or re.fullmatch(r'Fin \d+→Fin 25×Fin 30', t)) and v.startswith('!['))
    colsb = r'Finset\.univ\.filter(?:\(fun j(?::Fin 30)?=>∀i∈(\w+),' + zn + r' i j\)| fun j(?::Fin 30)?=>∀i∈(\w+),' + zn + r' i j)'

    def colsfun(v):
        mm = re.fullmatch(r'fun (\w+)(?::Finset\(Fin 25\))?=>' + colsb, v)
        return bool(mm) and mm.group(1) == (mm.group(2) or mm.group(3))
    cn = F.role(lambda t, v: colsfun(v))

    def boxfun(v):
        mm = re.fullmatch(r'fun (\w+)(?::Finset\(Fin 25\))?=>\(\1,(.*)\)', v)
        if not mm:
            return False
        b = mm.group(2)
        m2 = re.fullmatch(colsb, b)
        return (bool(m2) and (m2.group(1) or m2.group(2)) == mm.group(1)) or any(b == f'{c} {mm.group(1)}' for c in cn)
    bx = F.role(lambda t, v: boxfun(v))
    sets = {n: g.mk(setlist(v[1:-1])) for n, (t, v, _) in L.items()
            if t in ('', 'Finset(Fin 25)') and re.fullmatch(r'\{[\d,]+\}', v)}

    def setv(e):
        if re.fullmatch(r'\{[\d,]+\}', e):
            return g.mk(setlist(e[1:-1]))
        return sets.get(e)

    def fixblk(e, depth=0):
        """mask of a fixed block expression box{..} / box B / (B,c B) / a let of one, else None"""
        for b in bx:
            if e.startswith(b) and e[len(b):].lstrip(' ') and setv(e[len(b):].lstrip(' ')) is not None:
                return setv(e[len(b):].lstrip(' '))
        mm = re.fullmatch(r'\((.+),(\w+) (.+)\)', e)
        if mm and mm.group(2) in cn and mm.group(1) == mm.group(3) and setv(mm.group(1)) is not None:
            return setv(mm.group(1))
        if e in L and depth < 3 and e not in sets:
            return fixblk(L[e][1], depth + 1)
        return None
    slotf = {f'List.ofFn(fun {v}=>{b}(R {v}))' for v in 'tik' for b in bx} | \
            {f'List.ofFn(fun {v}=>(R {v},{c}(R {v})))' for v in 'tik' for c in cn}
    Ln, Bmask = None, None
    for n, (t, v, _) in L.items():
        el = v.split('::')
        if len(el) == 3 and el[2] in slotf and t == '':
            fx = [e for e in el[:2] if e != an]
            if len(fx) == 1 and an in el[:2] and fixblk(fx[0]) is not None:
                if Ln is not None:
                    raise NotShape('two lets look like L')
                Ln, Bmask = n, fixblk(fx[0])
    if Ln is None:
        raise NotShape('no L := a :: <box B> :: List.ofFn (fun t => box (R t))')
    if Bmask >> 25:
        raise NotShape('fixed set has rows >= 25')
    Hn = [n for n, (t, v, _) in L.items() for c in cn if v == f'fun i(x:Fin 25×Fin 30)=>x.1∈R i∧x.2∈{c}(R i)']
    Nn = [n for n, (t, v, _) in L.items() for c in cn if re.fullmatch(
        r'fun i j=>%s i j∧¬\(i∈%s\.1∧j∈%s\.2\)∧¬\(i∈(\w+)∧j∈%s \1\)' % (zn, an, an, c), v)
        and setv(re.fullmatch(r'.*¬\(i∈(\w+)∧.*', v).group(1)) == Bmask]
    a = tuple(g.mk(setlist(x)) for x in re.findall(r'\{([\d,]+)\}', L[an][1]))
    if not g.is_max(a):
        raise NotShape('a is not a maximal block')
    pins = [tuple(map(int, x)) for x in re.findall(r'\((\d+),(\d+)\)', L[sn][1])]
    mt = re.fullmatch(r'Fin (\d+)→.*', L[sn][0])
    if not pins or len(pins) > NSLOT or (mt and int(mt.group(1)) != len(pins)) or \
            L[sn][1] != '![' + ','.join(f'({i},{j})' for i, j in pins) + ']':
        raise NotShape('let s (pins)')
    core = {}
    for b in bx:
        for kb in ('k', 'k:Fin %d' % len(pins)):
            core[f'∀{kb},let r:={b}(R(Fin.ofNat 12 k.val));({sn} k).1∈r.1∧({sn} k).2∈r.2'] = 'pins'
    for h in Hn:
        for kb in ('k', 'k:Fin %d' % len(pins)):
            core[f'∀{kb},{h}(Fin.ofNat 12 k.val)({sn} k)'] = 'pins'
    nzr = f'(∀i,(∀j∈r.2,{zn} i j)→i∈r.1)∧∀j,(∀i∈r.1,{zn} i j)→j∈r.2'
    core[f'∀r∈{Ln},r.1.Nonempty∧r.2.Nonempty∧{nzr}'] = 'closedL'
    core[f'∀r∈{Ln},r.1.Nonempty∧r.2.Nonempty∧(∀i∈r.1,∀j∈r.2,{zn} i j)∧{nzr}'] = 'closedL'
    for c in cn:
        core[f'∀i,(R i).Nonempty∧({c}(R i)).Nonempty∧∀p,(∀j∈{c}(R i),{zn} p j)→p∈R i'] = 'closedR'
    core[f'∀i j,{zn} i j→∃r∈{Ln},i∈r.1∧j∈r.2'] = 'cover'
    for n_ in Nn:
        for h in Hn:
            core[f'∀p j,{n_} p j→∃i,{h} i(p,j)'] = 'cover'
    core[f'∀r∈{Ln},∀i∈r.1,∀j∈r.2,{zn} i j'] = 'zeros'
    spec = {'name': name, 'stmt': stmt, 'lead': lead, 'final': final, 'lets': top, 'a': a, 'pins': pins,
            'Bmask': Bmask, 'nslot': NSLOT, 'deg': DEG, 'flists': {}, 'dropped': [], 'slot': {}, 'F': None,
            'vacuous': None, 'form': form, 'binder': binder,
            'binder_typed': binder if form == 'nexR' or m.group(1) else '∀ R : Fin 12 → Finset (Fin 25),',
            'b': (Bmask, g.cols(Bmask)), 'body_raw': body}
    for n, (t, v, _) in L.items():   # F lists, as in P B R
        mm = re.fullmatch(r'List\(Finset\(Fin 25\)\)', t) and re.fullmatch(r'\[(.*)\]', v)
        if mm:
            els = [a[0] if e == f'{an}.1' else (setv(e) if re.fullmatch(r'\{[\d,]*\}', e) else None)
                   for e in split_top(mm.group(1), ',')]
            if None not in els:
                spec['flists'][n] = els
    seen = set()
    for x in F.atoms:
        q = F.norm(strip_par(x))
        if q in core:
            seen.add(core[q]); continue
        r = fixed_atom(q, spec, Hn)
        if r is None:
            spec['dropped'].append(ws(x)); continue
        part = False
        for c in r:
            if c == 'partial':
                part = True
            elif c[0] == 'F':
                if spec['F'] is not None:
                    spec['dropped'].append(ws(x))
                else:
                    spec['F'] = c[1]
            else:
                if not 0 <= c[0] < NSLOT:
                    raise NotShape(f'slot {c[0]}')
                spec['slot'].setdefault(c[0], []).append(c[1:])
        if part:
            spec['dropped'].append(ws(x) + ' [only its row used]')
    spec['dropped'] += F.dropped
    if concl is not None and nz(concl) != 'False':
        spec['dropped'].append('conclusion ' + ws(concl))
    need = {'pins', 'cover', 'rows', 'cols'}
    for x in F.atoms:
        q = F.norm(strip_par(x))
        if re.fullmatch(r'∀(\w+):Fin 25,3≤%s\.countP\(fun r=>\1∈r\.1\)' % Ln, q):
            seen.add('rows'); spec['dropped'].remove(ws(x))
        elif re.fullmatch(r'∀(\w+):Fin 30,3≤%s\.countP\(fun r=>\1∈r\.2\)' % Ln, q):
            seen.add('cols'); spec['dropped'].remove(ws(x))
    miss = sorted(need - seen) + ([] if seen & {'closedL', 'closedR'} else ['closed'])
    if miss:
        raise NotShape('core conjuncts missing: ' + ', '.join(miss))
    if 'closedL' in seen and not g.is_max((Bmask, g.cols(Bmask))):
        spec['vacuous'] = f'fixed block {g.bits(Bmask)} is not closed but L requires it'
    return spec


def fixed_atom(q, spec, Hn):
    """slot conditions of one normalised atom (fixed-B forms) or None"""
    neg = False
    m = re.fullmatch(r'¬(.*)', q)
    if m:
        neg, q = True, strip_par(m.group(1))
    R = r'R(?: (\d+)|\((\d+):Fin 12\))'

    def t_(m, k):
        return int(m.group(k) or m.group(k + 1))
    area = r'\(R (\d+)\)\.card\*\(\w+\(R \1\)\)\.2\.card'
    m = re.fullmatch(area + r'(=|≤|<|≥|>)(\d+)', q)
    if m:
        return [(int(m.group(1)), 'area', m.group(2), int(m.group(3)), neg)]
    m = re.fullmatch(r'(\d+)(=|≤|<|≥|>)' + area, q)
    if m:
        return [(int(m.group(3)), 'area', FLIP[m.group(2)], int(m.group(1)), neg)]
    card = r'\(' + R + r'\)\.card'
    m = re.fullmatch(card + r'(=|≤|<|≥|>)(\d+)', q)
    if m:
        return [(t_(m, 1), 'card', m.group(3), int(m.group(4)), neg)]
    m = re.fullmatch(r'(\d+)(=|≤|<|≥|>)' + card, q)
    if m:
        return [(t_(m, 3), 'card', FLIP[m.group(2)], int(m.group(1)), neg)]
    m = re.fullmatch(r'(?:\((\d+):Fin 25\)|(\d+))(∈|∉)' + R, q)
    if m:
        return [(t_(m, 4), 'row', 'in', int(m.group(1) or m.group(2)), neg != (m.group(3) == '∉'))]
    m = re.fullmatch(R + r'=\{([\d,]*)\}', q)
    if m and not neg:
        return [(t_(m, 1), 'eq', '=', g.mk(setlist(m.group(3))), False)]
    m = re.fullmatch(r'∃t,R t∈(\w+)', q)
    if m and not neg and m.group(1) in spec['flists']:
        return [('F', m.group(1))]
    m = re.fullmatch(r'∃t(?::Fin 12)?,(?:(\d+)≤t\.val∧)?R t=\{([\d,]*)\}', q)
    if m and not neg:
        nm = '__F' + str(len(spec['flists']))
        spec['flists'][nm] = [g.mk(setlist(m.group(2)))]
        return [('F', nm)] + (['partial'] if m.group(1) and int(m.group(1)) > 0 else [])
    m = re.fullmatch(r'∀(\w+):Fin 12,(?:\((\d+):Fin 25\)|(\d+))∈R \1↔\1∈\(\{([\d,]*)\}:Finset\(Fin 12\)\)', q)
    if m and not neg:
        r, ts = int(m.group(2) or m.group(3)), set(setlist(m.group(4)))
        if any(t >= NSLOT for t in ts):
            return None
        return [(t, 'row', 'in', r, t not in ts) for t in range(NSLOT)]
    for h in Hn:
        m = re.fullmatch(h + r' (\d+)\((\d+),(\d+)\)', q)
        if m and not neg:
            return [(int(m.group(1)), 'row', 'in', int(m.group(2)), False), 'partial']
    return None


def slot_ok(spec, t, blk):
    """does block blk = (rows, cols) satisfy every recognised condition on slot t (pin included)?"""
    P_, L_ = blk
    if t < len(spec['pins']):
        i, j = spec['pins'][t]
        if not (P_ >> i & 1 and L_ >> j & 1):
            return False
    for kind, op, n, neg in spec['slot'].get(t, []):
        if kind == 'card':
            v = CMP[op](g.pc(P_), n)
        elif kind == 'area':
            v = CMP[op](g.pc(P_) * g.pc(L_), n)
        elif kind == 'row':
            v = bool(P_ >> n & 1)
        elif kind == 'eq':
            v = P_ == n
        else:
            raise ValueError(kind)
        if v == neg:
            return False
    return True


def slot_desc(spec, t):
    s = []
    if t < len(spec['pins']):
        s.append('∋ %s' % (spec['pins'][t],))
    for kind, op, n, neg in spec['slot'].get(t, []):
        s.append(('¬' if neg else '') + {'card': f'|R|{op}{n}', 'area': f'area{op}{n}', 'row': f'{n}∈R',
                                         'eq': f'R={g.bits(n)}'}[kind])
    return ' '.join(s) or 'free'


if __name__ == '__main__':
    import json
    try:
        sp = parse(sys.argv[1])
    except NotShape as e:
        print('NOT-THIS-SHAPE', e); sys.exit(2)
    out = {k: v for k, v in sp.items() if k not in ('stmt', 'lead', 'final', 'body_raw')}
    out['slot'] = {t: slot_desc(sp, t) for t in range(NSLOT)}
    print(json.dumps(out, indent=1, default=str))
