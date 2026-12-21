#!/usr/bin/env python3
"""gen.py: write a complete Lean 4 + Mathlib proof for one vacuous piece of the "fees >= 1568" line.

Run with python3 -I (the script adds its own directory to sys.path).
  gen.py --main PATH/Main.lean --out proof.lean [--stub] [--limit 80000] [--form swar|base]

Reads the theorem line `theorem NAME :` and the statement from Main.lean (verbatim), checks that the
statement equals template_idx65.lean with `pair 65` replaced by `pair N`, computes the instance data
for index N, runs the exact Python simulation of the Lean search (must report: no family), and writes
OUT = import Mathlib + Fee869Lib.lean + Fee869Glue.lean [+ Fee869LibS.lean] + instance part + the verbatim
theorem.  --form swar (default) checks each kernel part through `childS` / `searchS_false` (SWAR row checks,
equal to `search` by proof); --form base writes the original `decide +kernel` leaves.
--stub replaces the kernel search by `sorry` (glue test only; never submit a stub).
"""
import os, re, sys, argparse, subprocess, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from inst import setup, ZR, F30  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument('--main', required=True)
ap.add_argument('--out', required=True)
ap.add_argument('--stub', action='store_true')
ap.add_argument('--limit', type=int, default=80000, help='max search leaves per kernel decide')
ap.add_argument('--form', choices=['swar', 'base'], default='swar',
                help='leaf form: swar (default since 2026-12-21, Fee869LibS.lean, ~2x faster) or base '
                     '(the original `decide +kernel` on `search`; fallback if the judge refuses swar)')
a = ap.parse_args()


def norm(s):
    return ' '.join(s.split())


def split_stmt(text):
    m = re.search(r'theorem\s+(\S+)\s*:', text)
    if not m:
        sys.exit('no theorem line found')
    name = m.group(1)
    rest = text[m.end():]
    e = rest.rfind(':=')
    if e < 0:
        sys.exit('no := after the statement')
    return name, rest[:e].strip('\n').rstrip()


main_text = open(a.main).read()
name, stmt = split_stmt(main_text)
ms = re.findall(r'\(pair (\d+)\)', stmt)
if len(ms) != 2 or ms[0] != ms[1]:
    sys.exit(f'could not read the index: {ms}')
N = int(ms[0])
_, tmpl = split_stmt(open(os.path.join(HERE, 'template_idx65.lean')).read())
expect = tmpl.replace('(pair 65)', f'(pair {N})')
if norm(expect) != norm(stmt):
    sys.exit('statement differs from the template (only the index may differ)')
if not 0 <= N < 869:
    sys.exit(f'index {N} out of range')

# ---------------- instance data ----------------
I = setup(N)
S, B, u, h = I['S'], I['B'], I['u'], I['h']
IB = sorted(set([0, 1, 5, 6, 13, 23]) | set(B))
assert h % 10 < len(IB) and IB[h % 10] == u
assert len(B) == len(set(B))


def pc(x):
    return bin(x).count('1')


rows = []
for r, i in enumerate(S):
    f = I['rows'][r]
    pcol = I['pin'].get(i, 0)
    if i in I['pin']:
        f = (f & ~(1 << pcol)) | (1 << 30)
    rows.append((i, ZR[i], f, pcol))
rows.sort(key=lambda x: (pc(x[2]), x[0]))   # data row n-1 (most needs) is searched first
n = len(rows)


def good(x):
    return x & (x - 1) == 0


def kids_py(b, Z, sl, pP, pb):
    """mirror of Fee869.kids (same order)"""
    if not sl:
        return [[]]
    (P, C), rest = sl[0], sl[1:]
    out = []
    if not (P == pP and not pb):
        out += [[(P + (1 << b), C & Z)] + l for l in kids_py(b, Z, rest, P, True)]
    out += [[(P, C)] + l for l in kids_py(b, Z, rest, P, False)]
    return out


def check_py(acc, done):
    for r, Nr in done:
        c = 0
        for P, C in acc:
            if P >> r & 1:
                c |= C
        if not good(Nr ^ (Nr & c)):
            return False
    return True


st = dict(nodes=0, leaves=0)


def search(m, done, sl):
    """returns (feasible, leaves, tree); tree = None or list of (check_ok, child_leaves, subtree)"""
    st['nodes'] += 1
    if m == 0:
        return True, 0, None
    b = m - 1
    Z, Nb = rows[b][1], rows[b][2]
    done2 = [(b, Nb)] + done
    tot = 0
    tree = []
    for ch in kids_py(b, Z, sl, 0, True):
        st['leaves'] += 1
        tot += 1
        if check_py(ch, done2):
            f, lv, sub = search(b, done2, ch)
            tot += lv
            tree.append((True, lv, sub, ch))
            if f:
                return True, tot, None
        else:
            tree.append((False, 0, None, ch))
    return False, tot, tree


t0 = time.time()
res, total_leaves, TREE = search(n, [], [(0, F30)] * 6)
print(f'index {N}: B={B} u={u} S={S} n={n}; search nodes {st["nodes"]} leaves {st["leaves"]} '
      f'({time.time() - t0:.1f} s python)')
if res:
    sys.exit(f'index {N}: the search finds six slot masks (feasible): not a vacuous piece, no proof written')

# ---------------- split into kernel checks of at most --limit leaves ----------------
thms = []      # (name, text) in dependency order
parts = []     # leaves per kernel decide


def emit(name, m, done_e, sl_e, leaves, tree):
    """theorem `name : search Zf Nf m done_e sl_e = false`"""
    if a.stub or leaves <= a.limit:
        parts.append(leaves)
        if a.form == 'swar' and not a.stub:
            thms.append(f'theorem {name} : search Zf Nf {m} {done_e} {sl_e} = false :=\n  '
                        f'searchS_false (n := {n}) (Zf := Zf) (Nf := Nf) (by decide) hNb (m := {m}) (by decide)\n'
                        f'    (sl := {sl_e}) (by decide +kernel) (by decide +kernel)\n')
            return
        thms.append(f'theorem {name} : search Zf Nf {m} {done_e} {sl_e} = false := by\n  '
                    + ('sorry' if a.stub else 'decide +kernel') + '\n')
        return
    b = m - 1
    d2 = f'(({b}, Nf {b}) :: {done_e})'
    K = len(tree)
    names = []
    for i, (ok, lv, sub, ch) in enumerate(tree):
        ce = f'((kids {b} (Zf {b}) {sl_e} 0 true).getD {i} [])'
        cn = f'{name}_c{i}'
        stmt = f'and (check {ce} {d2}) (search Zf Nf {b} {d2} {ce}) = false'
        if ok and lv + 1 > a.limit:
            emit(f'{name}_{i}', b, d2, ce, lv, sub)
            thms.append(f'theorem {cn} : {stmt} :=\n  and_false_of {name}_{i}\n')
        else:
            parts.append(1 + lv)
            if a.form == 'swar':
                thms.append(f'theorem {cn} : {stmt} :=\n  childS (n := {n}) (Zf := Zf) (Nf := Nf) (by decide) hNb (b := {b}) (by decide)\n'
                            f'    (ce := {ce}) (by decide +kernel) (by decide +kernel)\n')
            else:
                thms.append(f'theorem {cn} : {stmt} := by\n  decide +kernel\n')
        names.append(cn)
    hk = 'allLt_zero'
    for j, cn in enumerate(names):
        hk = f'(allLt_succ {hk} {cn})' if j + 1 < len(names) else f'(allLt_succ (P := PP) {hk} {cn})'
    P = (f'(fun i => and (check ((kids {b} (Zf {b}) {sl_e} 0 true).getD i []) {d2}) '
         f'(search Zf Nf {b} {d2} ((kids {b} (Zf {b}) {sl_e} 0 true).getD i [])) = false)')
    thms.append(f'theorem {name} : search Zf Nf {m} {done_e} {sl_e} = false :=\n'
                f'  split_node Zf Nf {b} {done_e} {sl_e} {K} (by decide +kernel)\n'
                f'    {hk.replace("PP", P)}\n')


emit('search_ok', n, '[]', '(List.replicate 6 (0, 2 ^ 30 - 1))', total_leaves, TREE)
print(f'kernel parts: {len(parts)}, largest {max(parts)} leaves (limit {a.limit})')

# ---------------- Lean output ----------------
def fin_list(xs):
    return '[' + ','.join(str(x) for x in xs) + ']'


Bs = '{' + ','.join(str(x) for x in B) + '}'
ns = f'I{N}'
inst = f'''
/-! ### instance: index {N}, B = {Bs}, u = {u}, rows of S in search order -/

namespace Fee869.{ns}

def SL : List (Fin 25) := {fin_list([r[0] for r in rows])}
def Zs : List ℕ := {fin_list([r[1] for r in rows])}
def Ns : List ℕ := {fin_list([r[2] for r in rows])}
def PL : List (Fin 30) := {fin_list([r[3] for r in rows])}
abbrev Sr (r : ℕ) : Fin 25 := SL.getD r 0
abbrev Zf (r : ℕ) : ℕ := Zs.getD r 0
abbrev Nf (r : ℕ) : ℕ := Ns.getD r 0
abbrev Pc (r : ℕ) : Fin 30 := PL.getD r 0
{{HNB}}
{{SEARCH}}
theorem hB : (pairC {N}).1 = ({Bs} : Finset (Fin 25)) := by decide +kernel

theorem hU : initialC ∪ ({Bs} : Finset (Fin 25)) =
    ({fin_list(IB)} : List (Fin 25)).toFinset := by decide +kernel

theorem hu : (pairC {N}).2 = {u} := by
  show ((initialC ∪ (pairC {N}).1).sort (· ≤ ·)).getD {h % 10} 0 = {u}
  rw [hB, hU, (List.toFinset_sort _ (by decide)).2 (by decide)]
  rfl

theorem hS : ∀ r : Fin {n}, Sr r.val ∈ (initialC ∪ ({Bs} : Finset (Fin 25))).erase {u} := by decide +kernel

theorem hZ : ∀ r : Fin {n}, ∀ j : Fin 30, zeroC (Sr r.val) j → (Zf r.val).testBit j.val = true := by
  decide +kernel

theorem hN : ∀ r : Fin {n}, ∀ j : Fin 30, (Nf r.val).testBit j.val = true →
    zeroC (Sr r.val) j ∧ ¬ coversC initialC (Sr r.val) j ∧ ¬ coversC {Bs} (Sr r.val) j := by
  decide +kernel

theorem hP : ∀ r : Fin {n}, (Nf r.val).testBit 30 = true →
    (Sr r.val, Pc r.val) ∈ pinsC ∧ (Nf r.val).testBit (Pc r.val).val = false := by
  decide +kernel

theorem hlt : ∀ r : Fin {n}, Nf r.val < 2 ^ 31 := by decide +kernel

theorem key (L : Fin 6 → Finset (Fin 25))
    (hL : ∀ i ∈ (initialC ∪ (pairC {N}).1).erase (pairC {N}).2, (restC (pairC {N}).1 L i).card ≤ 1) :
    False := by
  rw [hu, hB] at hL
  exact glue {n} Sr Zf Nf Pc {Bs} L search_ok hZ hN hP hlt (fun r => hL _ (hS r))

end Fee869.{ns}

theorem {name} :
{stmt} := by
  intro initial zero covers pins fees options pair rest B u L hL
  exact (Fee869.{ns}.key L hL).elim
'''

lib = open(os.path.join(HERE, 'Fee869Lib.lean')).read()
glue = open(os.path.join(HERE, 'Fee869Glue.lean')).read()
inst = inst.replace('{SEARCH}', '\n'.join(thms))
if a.form == 'swar':
    assert n <= 31
    inst = inst.replace('{HNB}', f'\ntheorem hNb : ∀ r < {n}, Nf r < 2 ^ 31 := by decide +kernel\n')
    libs = open(os.path.join(HERE, 'Fee869LibS.lean')).read()
    out = 'import Mathlib\n\n' + lib + '\n' + glue + '\n' + libs + inst
else:
    inst = inst.replace('{HNB}', '')
    out = 'import Mathlib\n\n' + lib + '\n' + glue + inst
open(a.out, 'w').write(out)
r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'check_hex.py'), a.out])
if r.returncode:
    sys.exit('hex/digit run check failed')
print(f'wrote {a.out} (form {a.form})' + (' (STUB: search is sorry)' if a.stub else ''))
