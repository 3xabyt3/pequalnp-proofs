# Lean bench: whole D layer of one rep class, equations computed in-kernel from S1 records (comb.c conventions)
import sys
k=int(sys.argv[1]); out=sys.argv[2]
cls=[l.split() for l in open('c01.txt')]
b2,b3=cls[k]
sols=[l.split()[1:] for l in open('s1all.txt') if int(l.split()[0])==k][:int(sys.argv[3])]
def sgn(q):
    s=1
    for i in range(5):
        for j in range(i+1,5):
            if q[i]>q[j]: s=-s
    return s
D=[]
for a in range(3):
  for b in range(3):
    if a==b: continue
    for r0 in range(3):
      for r1 in range(3):
        if r0==r1: continue
        rc=3-r0-r1; cc=3-a-b; q=[0]*5; q[0]=a+2;q[1]=b+2;q[r0+2]=0;q[r1+2]=1;q[rc+2]=cc+2
        D.append((a,b,r0,r1,rc,cc,sgn(q)%5))
import collections
B2=[int(x) for x in b2]; B3=[int(x) for x in b3]; inv=[0,1,3,2,4]
allsols=[l.split()[1:] for l in open('s1all.txt') if int(l.split()[0])==k]
S=[[ [int(c) for c in x] for x in s] for s in allsols]
cnt=collections.Counter()
for s1 in S:
  for s2 in S:
    for i,(a,b,r0,r1,rc,cc,sg) in enumerate(D):
      c0=s2[1][r0*3+a]*s2[0][rc*3+cc]%5; c1=s1[1][r1*3+b]*s1[0][rc*3+cc]%5
      h=(sg-s2[2][r0*3+a]*s1[2][r1*3+b]*B2[rc*3+cc]-s2[3][r0*3+a]*s1[3][r1*3+b]*B3[rc*3+cc])%5
      if c0==0 and c1==0 and h: cnt[i]+=1; break
D=[D[i] for i in sorted(range(36),key=lambda i:-cnt[i])]
print('one-perm kills by first index',sum(cnt.values()))
src=open('DProp.lean').read().replace('end DProp','')
L=lambda s: '['+','.join(s)+']'
body=f"""
def g (l : List Nat) (i : Nat) : F := ((l.getD i 0 : Nat) : F)
def fin18 (n : Nat) : Fin 18 := ⟨n % 18, Nat.mod_lt _ (by norm_num)⟩
def Dt : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [{', '.join(f'({a},{b},{r0},{r1},{rc},{cc},{sg})' for a,b,r0,r1,rc,cc,sg in D)}]
def eqs (B2 B3 s1 s2 : List Nat) : List Eqn := Dt.map fun ⟨a, b, r0, r1, rc, cc, sg⟩ =>
  ⟨fin18 (r1*3+b), g s2 (9+r0*3+a) * g s2 (rc*3+cc), fin18 (9+r0*3+a), g s1 (9+r1*3+b) * g s1 (rc*3+cc),
   (sg : F) - g s2 (18+r0*3+a) * g s1 (18+r1*3+b) * g B2 (rc*3+cc) - g s2 (27+r0*3+a) * g s1 (27+r1*3+b) * g B3 (rc*3+cc)⟩
def B2c : List Nat := {L(b2)}
def B3c : List Nat := {L(b3)}
set_option maxRecDepth 100000 in
def sols : List (List Nat) := [
{(','+chr(10)).join(L(''.join(s)) for s in sols)}]

def rowOK (i : Nat) : Bool := sols.all fun s2 => (run 4 (fun _ => none) (eqs B2c B3c (sols.getD i []) s2)).isNone
"""+''.join(f"""set_option maxRecDepth 100000 in
theorem row{i} : rowOK {i} = true := by decide +kernel
""" for i in range(len(sols)))+"""

end DProp
"""
open(out,'w').write(src+body); print('class',k,'sols',len(sols),'pairs',len(sols)**2)
