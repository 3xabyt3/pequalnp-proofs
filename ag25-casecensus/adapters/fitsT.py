"""fitsT — AG25 `ordered T → fits J T` skeleton (b70dcbefd382 and 12 kb siblings; built 2026-12-20, subagent for w6).

Statement: lets A (A.2 = fixed column set), M (= the AG25 table), z, rows, fits, key, ordered, J (fixed column set);
  ∀ (T : List (Finset (Fin 30))) (C : Finset (Fin 30)), <hyps> → False
with hyps (any order): ordered T, fits J T, C ∈ T, `S ≤ (T.map fun D => (rows D).card * D.card).sum`,
`(∀ D ∈ T, (rows D).card * D.card ≤ cap)` and predicates on C only: `(rows C).card op n`, `C.card op n`,
`(r : Fin 25) ∈/∉ rows C`, `(j : Fin 30) ∈/∉ C` combined with ∧ ∨ ¬ and parentheses (several C hypotheses = their
conjunction). `ordered T` is WLOG (fits / ∈ / sums are invariant under permuting T), so it is not a relaxation.
Anything else is DROPPED (sound relaxation; LOW then exits 4).

Model = pbr's (coverx_cut cx_lp.Model, imported read-only) with fixed blocks a = (rows A.2, A.2), b = (rows J, J),
nslot = T.length (12), deg 3, no pins, one slot t0 = 0 holding C: x_b >= 0 on the 360,905 closed blocks (= maximal
zero rectangles: C closed <=> C = cols(rows C), rows C, C nonempty), cover the zeros outside a and b, row / column
degree >= deg - fixed, the group row sum_{b in G} x_b >= 1 (C in T, C an option of group G), PLUS the area row
sum_b |rows b|*|b| x_b >= S (T's area sum, C included); blocks with area > cap get no column (their A rows are zeroed).
K = nslot (C counted as one of the 12 slots; = "residual LP > 11 free slots"). Case = option for C (closed block
meeting the C hypotheses); one branch. Cut: by-cases chain over rows of C (`((r : Fin 25) ∈ rows C)` inserted right
after the ∀ binder); a child re-parses here (row condition = a C predicate).
"""
import hashlib, json, os, re, sys
import numpy as np, scipy.sparse as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
import pbr  # noqa: E402  (pbr imports coverx_cut: cx_auto CA, cx_lp X, cx_parse CP)
from pbr import CA, X  # noqa: E402
import cc_engine as E  # noqa: E402
from cc_engine import NotShape  # noqa: E402

NAME, FAMILY, VERSION = 'fitsT', 'cover_exclusion', 'fitsT1'
BINDER = r'∀ \(T : List \(Finset \(Fin 30\)\)\) \(C : Finset \(Fin 30\)\), '
SETRX = r'\{([\d,\s]*)\}'


def ws(s):
    return re.sub(r'\s+', ' ', s).strip()


def setlist(s):
    return [int(x) for x in s.replace(' ', '').split(',') if x != '']


def split_top(s, sep):
    """split s on sep at paren depth 0"""
    out, depth, cur, i = [], 0, '', 0
    while i < len(s):
        ch = s[i]
        if ch in '([{⟨':
            depth += 1
        elif ch in ')]}⟩':
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            out.append(cur); cur = ''; i += len(sep); continue
        cur += ch; i += 1
    out.append(cur)
    return out


def strip_par(s):
    """drop parentheses enclosing the whole of s"""
    s = s.strip()
    while s.startswith('(') and s.endswith(')'):
        d = 0
        for k, ch in enumerate(s):
            d += ch in '([{⟨' and 1 or (ch in ')]}⟩' and -1 or 0)
            if d == 0:
                break
        if k != len(s) - 1:
            break
        s = s[1:-1].strip()
    return s


ATOMS = [  # (regex, numpy template, python template)
    (r'\(rows C\)\.card\s*(=|≠|≤|≥|<|>)\s*(\d+)', '(R {op} {n})', '(r {op} {n})'),
    (r'C\.card\s*(=|≠|≤|≥|<|>)\s*(\d+)', '(Cc {op} {n})', '(c {op} {n})'),
    (r'\((\d+) : Fin 25\) (∈|∉) rows C', 'ROW', 'ROW'),
    (r'\((\d+) : Fin 30\) (∈|∉) C', 'COL', 'COL'),
]
OPS = {'=': '==', '≠': '!=', '≤': '<=', '≥': '>=', '<': '<', '>': '>'}


def cpred(h):
    """C hypothesis -> (numpy expr over arrays R, Cc, P, L; python expr over r, c, p, l) or None"""
    s, npx, pyx, k = h, '', '', 0
    toks = []
    while k < len(s):
        if s[k].isspace():
            k += 1; continue
        if s[k] in '()' and not any(re.match(rx, s[k:]) for rx, _, _ in ATOMS):
            toks.append(s[k]); k += 1; continue
        if s[k] in '∧∨¬':
            toks.append(s[k]); k += 1; continue
        for rx, nt, pt in ATOMS:
            m = re.match(rx, s[k:])
            if m:
                if nt == 'ROW' or nt == 'COL':
                    v, mem = int(m.group(1)), m.group(2) == '∈'
                    a, b = ('P', 'p') if nt == 'ROW' else ('L', 'l')
                    toks.append(('(((%s >> %d) & 1) == %d)' % (a, v, mem), '(((%s >> %d) & 1) == %d)' % (b, v, mem)))
                else:
                    op, n = OPS[m.group(1)], int(m.group(2))
                    toks.append((nt.format(op=op, n=n), pt.format(op=op, n=n)))
                k += m.end(); break
        else:
            return None
    for t in toks:
        if isinstance(t, tuple):
            npx += t[0]; pyx += t[1]
        else:
            npx += {'∧': ' & ', '∨': ' | ', '¬': ' ~'}.get(t, t)
            pyx += {'∧': ' and ', '∨': ' or ', '¬': ' not '}.get(t, t)
    if not any(isinstance(t, tuple) for t in toks):
        return None
    try:
        compile(npx, '<c>', 'eval'); compile(pyx, '<c>', 'eval')
    except SyntaxError:
        return None
    return npx, pyx


LEAD_RX = (r'let A : Finset \(Fin 25\) × Finset \(Fin 30\) := \(SET, SET\); let M : List ℕ := \[([\d,\s]+)\]; '
           r'let z : Fin 25 → Fin 30 → Prop := fun i j (?:↦|=>) \(M\.getD i\.val 0\)\.testBit j\.val = false; '
           r'let rows := fun J : Finset \(Fin 30\) (?:↦|=>) Finset\.univ\.filter \(fun i : Fin 25 (?:↦|=>) ∀ j ∈ J, z i j\); '
           r'let fits := fun \(J : Finset \(Fin 30\)\) \(T : List \(Finset \(Fin 30\)\)\) (?:↦|=>) J\.card = (\d+) ∧ '
           r'\(rows J\)\.card = (\d+) ∧ \(J ∩ A\.2\)\.card = (\d+) ∧ T\.length = (\d+) ∧ let U := A\.2 :: J :: T; '
           r'\(∀ C ∈ U, C\.Nonempty ∧ \(rows C\)\.Nonempty ∧ ∀ j, \(∀ i ∈ rows C, z i j\) → j ∈ C\) ∧ '
           r'\(∀ i j, z i j → ∃ C ∈ U, i ∈ rows C ∧ j ∈ C\) ∧ '
           r'\(∀ i : Fin 25, (\d+) ≤ U\.countP \(fun C (?:↦|=>) decide \(i ∈ rows C\)\)\) ∧ '
           r'\(∀ j : Fin 30, (\d+) ≤ U\.countP \(fun C (?:↦|=>) decide \(j ∈ C\)\)\); '
           r'let key := fun C : Finset \(Fin 30\) (?:↦|=>) \(∑ j ∈ C, 2\^j\.val : ℕ\); '
           r'let ordered := fun T : List \(Finset \(Fin 30\)\) (?:↦|=>) T\.Pairwise \(fun J K (?:↦|=>) key J ≤ key K\); '
           r'let J : Finset \(Fin 30\) := SET; ').replace('SET', SETRX)


class Problem(pbr.Problem):
    def __init__(self, main, **kw):
        name, stmt = E.read_main(main)
        if not stmt:
            raise NotShape('no theorem statement')
        sp_ = E.binder_split(stmt, BINDER)
        if not sp_:
            raise NotShape('no `∀ (T : List (Finset (Fin 30))) (C : Finset (Fin 30)),` binder')
        lead, binder, rest = sp_
        m = re.fullmatch(LEAD_RX, ws(lead) + ' ')
        if not m:
            raise NotShape('leading lets differ from the fitsT skeleton (A, M, z, rows, fits, key, ordered, J)')
        A1, A2, Ml, jc, rjc, ijc, tlen, rdeg, cdeg, Js = m.groups()
        if [int(x) for x in Ml.replace(' ', '').split(',')] != X.g.M:
            raise NotShape('M is not the AG25 table')
        if rdeg != cdeg:
            raise NotShape('row / column degrees differ')
        g = X.g
        A2m, Jm = g.mk(setlist(A2)), g.mk(setlist(Js))
        self.name, self.stmt, self.lead, self.binder, self.rest = name, stmt, lead, binder, rest
        self.family, self.t0, self.cnt = FAMILY, 0, None
        self.A2, self.J = setlist(A2), setlist(Js)
        vac = []
        if bin(Jm).count('1') != int(jc) or bin(g.rows(Jm)).count('1') != int(rjc) or \
                bin(Jm & A2m).count('1') != int(ijc):
            vac.append('J fails its fits card conditions')
        for nm, c in (('A.2', A2m), ('J', Jm)):
            if c == 0 or g.rows(c) == 0 or g.cols(g.rows(c)) != c:
                vac.append(f'{nm} is not a closed column set')
        hyps = split_top(rest, ' → ')
        if not hyps or ws(hyps[-1]) != 'False':
            raise NotShape('conclusion is not False')
        seen, preds, self.dropped, self.chyps = set(), [], [], []
        self.S, self.cap = 0, None
        for h in hyps[:-1]:
            h0 = strip_par(ws(h))
            if h0 == 'ordered T':
                seen.add('ordered'); continue
            if h0 == 'fits J T':
                seen.add('fits'); continue
            if h0 == 'C ∈ T':
                seen.add('mem'); continue
            mm = re.fullmatch(r'(\d+) ≤ \(T\.map fun D (?:=>|↦) \(rows D\)\.card \* D\.card\)\.sum', h0)
            if mm:
                self.S = max(self.S, int(mm.group(1))); continue
            mm = re.fullmatch(r'∀ D ∈ T, \(rows D\)\.card \* D\.card ≤ (\d+)', h0)
            if mm:
                self.cap = int(mm.group(1)) if self.cap is None else min(self.cap, int(mm.group(1))); continue
            cp = cpred(h0)
            if cp:
                preds.append(cp); self.chyps.append(h0); continue
            self.dropped.append(h0)
        if seen != {'ordered', 'fits', 'mem'}:
            raise NotShape(f'missing core hypotheses {sorted({"ordered", "fits", "mem"} - seen)}')
        if not preds:
            raise NotShape('no hypothesis on C (case variable)')
        if vac:
            raise NotShape('vacuous statement (' + '; '.join(vac) + '): prove it directly')
        self.preds = preds
        self.nslot, self.deg = int(tlen), int(rdeg)
        self.spec = {'name': name, 'stmt': stmt, 'lead': lead, 'a': (g.rows(A2m), A2m), 'b': (g.rows(Jm), Jm),
                     'deg': self.deg, 'nslot': self.nslot, 'pins': [], 'slot': {}, 'F': None, 'flists': {},
                     'dropped': self.dropped, 'Bmask': g.rows(Jm)}
        self.key = hashlib.sha256(json.dumps([VERSION, self.A2, self.J, self.nslot, self.deg, self.S, self.cap,
                                              g.M]).encode()).hexdigest()[:16]
        self.cases = self._enum()
        self.branches = [(None, None)]
        M = X.Model(self.spec, 0, (None, None))
        B = X.base()
        area = (B['pcP'] * B['pcL']).astype(float)
        cols = [M.A.tocsc()]
        if self.S > 0:
            cols.append(sp.csc_matrix(area[:, None])); M.rhs = np.append(M.rhs, float(self.S)); M.n += 1
            M.names.append('area')
        A = sp.hstack(cols).tocsr()
        if self.cap is not None and (area > self.cap).any():
            A = sp.diags((area <= self.cap).astype(float)) @ A
        M.A = A.tocsr()
        self.models = {0: M}
        self.cmap = {0: [(0, True)]}

    def _enum(self):
        """options for C: closed blocks meeting every C hypothesis (and the area cap); numpy mask vs a per-block
        python evaluation (independent translation of the same hypotheses), compared as sets"""
        B = X.base(); P, L = B['P'], B['L']
        env = {'R': B['pcP'], 'Cc': B['pcL'], 'P': P, 'L': L}
        ok = np.ones(len(P), bool)
        for npx, _ in self.preds:
            ok &= np.asarray(eval(npx, {'__builtins__': {}}, env), bool)
        if self.cap is not None:
            ok &= B['pcP'] * B['pcL'] <= self.cap
        a = set(np.nonzero(ok)[0].tolist())
        b = set()
        pys = [compile(p, '<c>', 'eval') for _, p in self.preds]
        for k in range(len(P)):
            p, l = int(P[k]), int(L[k])
            r, c = bin(p).count('1'), bin(l).count('1')
            if self.cap is not None and r * c > self.cap:
                continue
            e = {'r': r, 'c': c, 'p': p, 'l': l}
            if all(eval(x, {'__builtins__': {}}, e) for x in pys):
                b.add(k)
        if a != b:
            raise NotShape(f'case enumeration mismatch ({len(a)} vs {len(b)})')
        if not a:
            raise NotShape('vacuous statement (no closed block meets the C hypotheses): prove it directly')
        return sorted(a, key=lambda k: X.g.bits(int(P[k])))

    # ---- text / bookkeeping
    def head(self):
        return (f'fitsT A.2={self.A2} J={self.J}, C: {" ; ".join(self.chyps)} ({len(self.cases)} options), '
                f'area sum >= {self.S}, cap {self.cap}, K {self.nslot}')

    def case_desc(self):
        return f'C options ({" ; ".join(self.chyps)})'

    def case_txt(self, o):
        B = X.base()
        return f'rows {X.g.bits(int(B["P"][o]))} cols {X.g.bits(int(B["L"][o]))}'

    def branch_txt(self, bi):
        return 'C fixed, ' + str(self.nslot - 1) + ' free slots'

    def K(self, bi, G=None):
        return self.nslot

    def recut_block(self):
        if any(re.search(r'rows C', h) and re.search(r'Fin 25\)', h) for h in self.chyps) and not os.environ.get('CX_RECUT'):
            return 'C already carries row conditions (a fitsT child?)'

    def children(self, chain):
        return [self.lead + self.binder + c + ' → ' + self.rest for c in E.row_conds('rows C', chain)]

    def glue(self, chain, hc):
        lets = E.top_lets(self.lead)
        body = [f'  intro {" ".join(hc)}' + (' ' + ' '.join(lets) if lets else ''), '  intro T C',
                f'  by_cases ecx0 : ({chain[0]} : Fin 25) ∈ rows C']
        ind = '  '
        for k in range(len(chain)):
            prev = [f'ecx{i}' for i in range(k + 1)]
            arg = '⟨' + ', '.join(prev) + '⟩' if k else 'ecx0'
            body.append(f'{ind}· exact {hc[k]} T C {arg}')
            if k + 1 < len(chain):
                body.append(f'{ind}· by_cases ecx{k + 1} : ({chain[k + 1]} : Fin 25) ∈ rows C')
                ind += '  '
            else:
                arg = '⟨' + ', '.join(prev) + '⟩' if len(prev) > 1 else prev[0]
                body.append(f'{ind}· exact {hc[k + 1]} T C {arg}')
        return body

    def model_json(self):
        return {'key': self.key, 'adapter': NAME, 'version': VERSION, 'A2': self.A2, 'J': self.J, 'nslot': self.nslot,
                'deg': self.deg, 'area_sum': self.S, 'cap': self.cap, 'C': self.chyps, 'options': len(self.cases),
                'K': self.nslot, 'dropped': self.dropped, 'wlog': ['ordered T']}

    def low_txt(self, bi, o, v):
        return f'option C = {self.case_txt(o)}: exact LP {v:.4f} <= K {self.nslot} (C + {self.nslot - 1} free slots)'

    def cut_var(self):
        return 'rows C'

    def cut_extra(self):
        return {}

    def row_note(self, res, n):
        return (f'fitsT J={self.J} C {" ; ".join(self.chyps)}: casecensus {res["children"]}-child cut by rows C '
                f'{"/".join(map(str, res["chain"]))} (all {n} C options residual LP > {self.nslot - 1} free slots)')
