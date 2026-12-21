#!/usr/bin/env python3
# tool: Lean refutation file (a kernel-checked proof that the 3x3-matrix 'short words' statement is false) from a witness JSON {A,B,pA,pB: matrices/vectors N,u,v,a,b,h} and the unit's pack.json (opposite-layout det-pattern units, af86 shape)
# in: genref.py <witness.json> <pack.json> <out.lean>   out: out.lean; prints the minor witnesses
# by: linux-harvest-D 2026-12-20 (from work/scratch/w2/paf86/genref.py)
import json,sys
if len(sys.argv) != 4: print(__doc__ or "usage: emit_refutation_det_pattern.py witness.json pack.json out.lean (see the # tool: header)"); sys.exit(2)
W=json.load(open(sys.argv[1])); pk=json.load(open(sys.argv[2])); out=sys.argv[3]
ref=pk['write']['refute']; thm=pk['write']['theorem']
def outer(a,b): return [[a[i]*b[j] for j in range(3)] for i in range(3)]
def add(X,Y): return [[X[i][j]+Y[i][j] for j in range(3)] for i in range(3)]
def mats(S,p):
    N=S['N'];u=S['u'];v=S['v'];M={'nf':N,'nt':add(N,outer(u,v)),'F':[],'T':[]}
    for c in range(3):
        a,b,h=S['a'][c],S['b'][c],S['h'][c]; F=add(N,outer(a,b)); M['F'].append(F)
        M['T'].append(add(F,outer(u,[v[j]+h*b[j] for j in range(3)])) if p[c]=='T' else add(F,outer([u[i]+h*a[i] for i in range(3)],v)))
    return M
def mat(m): return '!!['+';'.join(','.join(str(t) for t in r) for r in m)+']'
def vec(v): return '!['+','.join(str(t) for t in v)+']'
def mdef(name,M):
    return f'''def {name} : L → Matrix (Fin 3) (Fin 3) ℤ
  | (none, false) => {mat(M['nf'])}
  | (none, true) => {mat(M['nt'])}
  | (some c, false) => ![{', '.join(mat(x) for x in M['F'])}] c
  | (some c, true) => ![{', '.join(mat(x) for x in M['T'])}] c
'''
MA=mats(W['A'],W['pA']); MB=mats(W['B'],W['pB'])
def pq(X): return '![' + ', '.join('!['+', '.join(vec(X[c][k]) for k in range(2))+']' for c in range(3)) + ']'
def fitproof(name,S):
    s=f"  · refine ⟨{vec(S['u'])}, {vec(S['v'])}, by intro i j; fin_cases i <;> fin_cases j <;> simp [{name}], ?_⟩\n    intro c\n    fin_cases c\n"
    for c in range(3):
        s+=f"    · refine ⟨by simp [{name}, Matrix.det_fin_three], {vec(S['a'][c])}, {vec(S['b'][c])}, {S['h'][c]}, by intro i j; fin_cases i <;> fin_cases j <;> simp [{name}]⟩\n"
    return s
# minor witnesses
mins=[]
for c in range(3):
    m=MB['T'][c]; f=None
    for i in range(3):
        for k in range(3):
            for j in range(3):
                for l in range(3):
                    if f is None and m[i][j]*m[k][l]!=m[i][l]*m[k][j]: f=(i,k,j,l)
    assert f; mins.append(f)
NS='W2AF86'
sc=lambda w: f"(∑ k : Fin 2, (∑ i, P0 c k i * ({w}.foldl (fun z e => (Am e).mulVec z) x0) i) * (∑ i, Q0 c k i * ({w}.reverse.foldl (fun z e => (Bm e).mulVec z) y0) i))"
cl=lambda w: f"(∀ e ∈ {w}, e.2 = true ∨ e.1 = some c)"
body=f'''import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace {NS}

abbrev L := Option (Fin 3) × Bool

{mdef('Am',MA)}
{mdef('Bm',MB)}
def x0 : Fin 3 → ℤ := {vec(W['x'])}
def y0 : Fin 3 → ℤ := {vec(W['y'])}
def P0 : Fin 3 → Fin 2 → Fin 3 → ℤ := {pq(W['P'])}
def Q0 : Fin 3 → Fin 2 → Fin 3 → ℤ := {pq(W['Q'])}

lemma t0 : ∀ c : Fin 3, ({sc('([] : List L)')} ≠ 0 ↔ {cl('([] : List L)')}) := by decide +kernel
lemma t1 : ∀ a : L, ∀ c : Fin 3, ({sc('[a]')} ≠ 0 ↔ {cl('[a]')}) := by decide +kernel
lemma t2 : ∀ a b : L, (([a,b].filter fun e => e.1.isNone).length ≤ 1) → ∀ c : Fin 3, ({sc('[a,b]')} ≠ 0 ↔ {cl('[a,b]')}) := by decide +kernel

end {NS}

open {NS} in
{ref.rstrip().removesuffix('sorry').rstrip()}
  intro H
  apply H
  refine ⟨Am, Bm, x0, y0, P0, Q0, ⟨?_, ?_⟩, ?_, ?_⟩
{fitproof('Am',W['A'])}{fitproof('Bm',W['B'])}  · intro c
    fin_cases c
{''.join(f"    · exact ⟨{i}, {k}, {j}, {l}, by decide⟩{chr(10)}" for (i,k,j,l) in mins)}  · intro w hw c
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨d, w⟩⟩⟩
    · exact t0 c
    · exact t1 a c
    · exact t2 a b hw.2 c
    · exact absurd hw.1 (by simp)
'''
open(out,'w').write(body)
print('written',out,mins)
