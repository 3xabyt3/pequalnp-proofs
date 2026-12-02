"""Emit a Lean file for L-pcx-189 from a decR .proof pickle, reusing the generic checker of merged L_pcx_199.
usage: emitL.py model.proof bound name out.lean   (name: theorem suffix, e.g. L_pcx_189)"""
import sys,pickle,re
lines,out=pickle.load(open(sys.argv[1],'rb')); bound=int(sys.argv[2]); name=sys.argv[3]
src=open(sys.argv[0].rsplit('/',1)[0]+'/s199.lean').read()
gen=src[src.index('theorem memD'):src.index('def cert')]
lit=lambda l:'((%d, %d), %s)'%(l[0][0],l[0][1],'true' if l[1] else 'false')
term=lambda t:'{'+', '.join(lit(l) for l in sorted(t))+'}'
kl=lambda L:'∅' if not L else '{'+', '.join(term(t) for t in sorted(L,key=lambda t:(len(t),sorted(t))))+'}'
A=len(lines)-len(out); ents=[]
import itertools as it
P=[(i,h) for i in range(4) for h in range(3)]
for a in range(A):
    L=lines[a]; cls=sorted(l for t in L for l in t)
    ents.append('(%s, .ax {%s})'%(kl(L),', '.join(lit(l) for l in cls)))
for d,c,e,kind,R in out:
    ti=lambda p:d-1-p
    prov=None
    # recover pivot data
    C,D=lines[c],lines[e]
    neg=lambda l:(l[0],not l[1])
    if kind in('cl','cp','cut'):
        cands=[T for T in C if all(frozenset([neg(l)]) in D for l in T) and (C-{T})|(D-{frozenset([neg(l)]) for l in T})==R]
        T=cands[0]; ents.append('(%s, .cut %d %d %s)'%(kl(R),ti(c),ti(e),term(T)))
    else:
        cands=[(T1,T2) for T1 in C for T2 in D if len(T1)==1 and len(T2)==1 and (C-{T1})|(D-{T2})|{T1|T2}==R]
        T1,T2=cands[0]; ents.append('(%s, .ai %d %d %s %s)'%(kl(R),ti(c),ti(e),term(T1),term(T2)))
ents.reverse()
ns=f'PEqualNP.Outside.{name}_aux'
f=open(sys.argv[4],'w')
f.write(f"""import Mathlib
import PEqualNP.Defs

-- An explicit Res(2) refutation of PHP(4,3) with {len(lines)} lines, checked by a verified checker (chkK, chkK_sound) run in the kernel.
-- The checker (memD, KStep, chkK, chkK_sound, axPHP, axPHP_sound) is copied unchanged from the merged L_pcx_199.

namespace {ns}

open PEqualNP.ProofComplexity

{gen}def cert : List (KLine (Fin 4 × Fin 3) × KStep (Fin 4 × Fin 3)) := [
  {(','+chr(10)+'  ').join(ents)}]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : chkK 2 (axPHP 4 3) cert = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hm : (∅ : KLine (Fin 4 × Fin 3)) ∈ cert.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hl : (cert.map Prod.fst).length ≤ {bound} := by decide +kernel

end {ns}

theorem PEqualNP.Outside.{name} : (∃ π : List (PEqualNP.ProofComplexity.KLine (Fin 4 × Fin 3)), PEqualNP.ProofComplexity.IsResKRefutation 2 (PEqualNP.ProofComplexity.PHP 4 3) π ∧ π.length ≤ {bound}) := by
  exact ⟨{ns}.cert.map Prod.fst, ⟨{ns}.chkK_sound 2 _ ({ns}.axPHP 4 3) ({ns}.axPHP_sound 4 3) _ {ns}.hc, {ns}.hm⟩, {ns}.hl⟩
""")
print('wrote',sys.argv[4],len(lines),'lines')
