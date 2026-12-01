import json, collections, sys
S='.'  # run from a folder holding Glue.lean, recut.txt and cut/summary.json (Fable's scratch layout)
PR=1000003
RIN=[445830, 853966, 778188, 118539, 354147, 114961]
PAIRS={'01':(32,318238,981558),'02':(16,661988,562030),'03':(35,361717,202652),'04':(42,906791,893189),'05':(29,928840,631954),'12':(2,315130,317021),'13':(21,3307,969198),'14':(28,558594,649519),'15':(15,301659,667268),'23':(5,478021,418706),'24':(12,604250,528085),'25':(44,545120,348029),'34':(31,458555,14131),'35':(18,168292,65208),'45':(25,228013,241095)}
G1=['%d%d'%(u,v) for u in range(7) for v in range(u+1,7)]
pieces=json.load(open(S+'/cut/summary.json'))['pieces']
IMP=1.35
NS='PEqualNP.Outside.L_meta_45600'
def w(v,r): return 'Nat.beq (Nat.mod %s %d) %d'%(v,PR,r)
def two(a,b): return '(%s && %s) || (%s && %s)'%(w('x',a),w('y',b),w('x',b),w('y',a))
def body(pair,g1):
    u,v=int(g1[0]),int(g1[1])
    if v<6: return two(RIN[u],RIN[v])
    return '(%s) || (%s)'%(two(RIN[u],PAIRS[pair][1]),two(RIN[u],PAIRS[pair][2]))
def orfold(pair,classes): return ' || '.join('(%s)'%body(pair,g) for g in classes)
# short = inside a file with `open NS`; full = fully qualified, for cases.txt
def bc2(P,M,P2,idn,full=False):
    q=(NS+'.') if full else ''
    return '%sBinarySearch.binaryCheck2 %srkDef (%s) %s (%s) [] (%spr %scut3 0) 0 13 0 (2 ^ %d) 1 = false'%(q,q,P,M,P2,q,q,idn)
def chk(idn,full=False):
    q=(NS+'.') if full else ''
    return '%sBinarySearch.chk [] (%spr %scut3 0) 0 13 0 (2 ^ %d) 1 = false'%(q,q,q,idn)
PALL='fun _ => true'
LISTA={'01':['02','04','06','16','23','34','46','13','56'],'02':['04'],'04':['02','06','12','13','24','35','46']}
def partA(pair,full=False): return bc2(PALL,'true','fun _ x y => '+orfold(pair,LISTA[pair]),PAIRS[pair][0],full)
def partB(pair,full=False): return bc2(PALL,'false','fun _ x y => !(%s)'%orfold(pair,LISTA[pair]),PAIRS[pair][0],full)
CASES=[[('A','01')],[('B','01')],[('B','02')],[('W','12'),('W','45')],[('W','05'),('A','02')],[('W','24')],[('W','03')],[('B','04')],[('W','23'),('W','35')],[('W','13'),('W','15')],[('W','34'),('W','25')],[('W','14'),('A','04')]]
def stmt(item,full=False):
    kind,pair=item
    return chk(PAIRS[pair][0],full) if kind=='W' else (partA(pair,full) if kind=='A' else partB(pair,full))
def case_stmt(k,full=False): return ' ∧ '.join('(%s)'%stmt(it,full) for it in CASES[k])
def classes_of(item):
    kind,pair=item
    return G1 if kind=='W' else (LISTA[pair] if kind=='A' else [g for g in G1 if g not in LISTA[pair]])
def secs(item):
    kind,pair=item; cs=set(classes_of(item)); t=0; n=0
    for nme,(c,r) in pieces.items():
        p,g,o1,o0=nme[1:].split('_')
        if p==pair and g in cs: t+=c-IMP; n+=1
    return t,n
HELPERS='''theorem emB (b : Bool) : true = (b || !b) := by cases b <;> rfl
theorem splitD (b d : Bool) : b = (((d == false) && b) || ((d == true) && b)) := by cases d <;> cases b <;> rfl
theorem splitC (r c : Bool) : r = ((r && c) || (r && !c)) := by cases r <;> cases c <;> rfl
theorem topUnionP (rk : ℕ) {U A B : Bool → Bool} (h : ∀ w, U w = (A w || B w)) (M : Bool) (P2 : Bool → ℕ → ℕ → Bool)
    (l m g K H ph k t z : ℕ) (v : List W) :
    (BinarySearch.binaryTop2 rk A M P2 l m g K H ph k t z v || BinarySearch.binaryTop2 rk B M P2 l m g K H ph k t z v) =
      BinarySearch.binaryTop2 rk U M P2 l m g K H ph k t z v := by
  simp only [BinarySearch.binaryTop2, BinarySearch.combineChoice, BinarySearch.testUnion, Bool.or_self, BinarySearch.orFlag,
    BinarySearch.binaryNode_union rk h]
theorem checkUnionP (rk : ℕ) {U A B : Bool → Bool} (h : ∀ w, U w = (A w || B w)) (M : Bool) (P2 : Bool → ℕ → ℕ → Bool)
    (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    (BinarySearch.binaryCheck2 rk A M P2 E Q Z K t H ph || BinarySearch.binaryCheck2 rk B M P2 E Q Z K t H ph) =
      BinarySearch.binaryCheck2 rk U M P2 E Q Z K t H ph := by
  have hs : ∀ l m g b p v, (BinarySearch.binaryStart2 rk A M P2 l m g b K t p H ph v || BinarySearch.binaryStart2 rk B M P2 l m g b K t p H ph v) =
      BinarySearch.binaryStart2 rk U M P2 l m g b K t p H ph v := fun l m g b p v => by
    unfold BinarySearch.binaryStart2; simp only [BinarySearch.combineChoice, Bool.or_self]
    cases hasP p v; rfl; cases Nat.ble v.length (Nat.sub (Nat.succ K) t); rfl
    simp only [child, BinarySearch.combineChoice, Bool.or_self, st_eq, topUnionP rk h]
  unfold BinarySearch.binaryCheck2; simp only [frc_eq, stR_eq, st_eq, BinarySearch.subUnion]; congr 1; funext r; exact hs _ _ _ _ _ r
theorem joinP {M : Bool} {P2 : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (h0 : BinarySearch.binaryCheck2 rkDef (fun d => d == false) M P2 E Q Z K t H ph = false)
    (h1 : BinarySearch.binaryCheck2 rkDef (fun d => d == true) M P2 E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef (fun _ => true) M P2 E Q Z K t H ph = false := by
  rw [← checkUnionP rkDef (U := fun _ => true) (A := fun d => d == false) (B := fun d => d == true) (fun w => by cases w <;> rfl) M P2 E Q Z K t H ph, h0, h1]; rfl
theorem joinD {P : Bool → Bool} {Qf : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (h0 : BinarySearch.binaryCheck2 rkDef P false (fun d x y => (d == false) && Qf d x y) E Q Z K t H ph = false)
    (h1 : BinarySearch.binaryCheck2 rkDef P false (fun d x y => (d == true) && Qf d x y) E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef P false Qf E Q Z K t H ph = false :=
  BinarySearch.bc2Join (M := false) (U := Qf) rfl (fun d x y => splitD (Qf d x y) d) h0 h1
theorem joinOr {P : Bool → Bool} {A B : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (ha : BinarySearch.binaryCheck2 rkDef P false A E Q Z K t H ph = false)
    (hb : BinarySearch.binaryCheck2 rkDef P false B E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef P false (fun d x y => A d x y || B d x y) E Q Z K t H ph = false :=
  BinarySearch.bc2Join (M := false) rfl (fun _ _ _ => rfl) ha hb
theorem joinSplit {P : Bool → Bool} {R C : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (h1 : BinarySearch.binaryCheck2 rkDef P false (fun d x y => R d x y && C d x y) E Q Z K t H ph = false)
    (h2 : BinarySearch.binaryCheck2 rkDef P false (fun d x y => R d x y && !(C d x y)) E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef P false R E Q Z K t H ph = false :=
  BinarySearch.bc2Join (M := false) (U := R) rfl (fun d x y => splitC (R d x y) (C d x y)) h1 h2
theorem joinEm {P : Bool → Bool} {A : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (h : BinarySearch.binaryCheck2 rkDef P false A E Q Z K t H ph = false)
    (hl : BinarySearch.binaryCheck2 rkDef P false (fun d x y => !(A d x y)) E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef P false (fun _ _ _ => true) E Q Z K t H ph = false :=
  BinarySearch.bc2Join (M := false) (U := fun _ _ _ => true) rfl (fun d x y => emB (A d x y)) h hl
theorem joinUnary {P : Bool → Bool} {A : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (hu : BinarySearch.binaryCheck2 rkDef P true (fun _ _ _ => false) E Q Z K t H ph = false)
    (h : BinarySearch.binaryCheck2 rkDef P false A E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef P true A E Q Z K t H ph = false :=
  BinarySearch.bc2Join (M := true) (M1 := true) (M2 := false) (U := A) rfl (fun _ _ _ => rfl) hu h
theorem toChk {H : ℕ}
    (h : BinarySearch.binaryCheck2 rkDef (fun _ => true) true (fun _ _ _ => true) [] (pr cut3 0) 0 13 0 H 1 = false) :
    BinarySearch.chk [] (pr cut3 0) 0 13 0 H 1 = false :=
  ((BinarySearch.binaryCheck_all [] (pr cut3 0) 0 13 0 H 1).symm.trans
    ((BinarySearch.binaryCheck2_all rkDef (fun _ => true) [] (pr cut3 0) 0 12 0 H 1).symm.trans h))
'''
def gen_item(item, tag, decl):
    """lines proving stmt(item); decl(name, statement) -> list of lines declaring a raw piece (axiom or decide)"""
    kind,pair=item; idn=PAIRS[pair][0]; cls=classes_of(item); L=[]
    present=collections.defaultdict(set)
    for nme in pieces:
        p,g,o1,o0=nme[1:].split('_')
        if p==pair: present[g].add((o1,o0))
    def class_lemma(i,g,Q):
        # Q: text of predicate body in d x y. returns lemma name proving bc2 PALL false (fun d x y => Q)
        nm='%s_c%s'%(tag,g); var=present[g]
        if var=={('x','x')}:
            L.extend(decl(nm, bc2(PALL,'false','fun d x y => %s'%Q,idn)))
            return nm
        for o,ob in (('and','false'),('or','true')):
            P2='fun d x y => (d == %s) && (%s)'%(ob,Q)
            if (o,'x') in var:
                L.extend(decl('%s_%s'%(nm,o), bc2(PALL,'false',P2,idn)))
            else:
                assert (o,'and') in var and (o,'or') in var, (pair,g,var)
                L.extend(decl('%s_%s_and'%(nm,o), bc2('fun d => d == false','false',P2,idn)))
                L.extend(decl('%s_%s_or'%(nm,o), bc2('fun d => d == true','false',P2,idn)))
                L.append('theorem %s_%s : %s := joinP %s_%s_and %s_%s_or'%(nm,o,bc2(PALL,'false',P2,idn),nm,o,nm,o))
        L.append('theorem %s : %s := joinD %s_and %s_or'%(nm, bc2(PALL,'false','fun d x y => %s'%Q,idn), nm, nm))
        return nm
    if kind in ('W','A'):
        names=[class_lemma(i,g,'(%s)'%body(pair,g)) for i,g in enumerate(cls)]
        acc=names[0]
        for i,nm in enumerate(names[1:]):
            acc='(joinOr %s %s)'%(acc,nm)
        big=orfold(pair,cls)
        L.extend(decl('%s_unary'%tag, bc2(PALL,'true','fun _ _ _ => false',idn)))
        if kind=='A':
            L.append('theorem %s_stmt : %s := joinUnary %s_unary %s'%(tag,stmt(item),tag,acc))
        else:
            L.extend(decl('%s_left'%tag, bc2(PALL,'false','fun d x y => !(%s)'%big,idn)))
            L.append('theorem %s_stmt : %s := toChk (joinUnary %s_unary (joinEm %s %s_left))'%(tag,stmt(item),tag,acc,tag))
    else:
        R='!(%s)'%orfold(pair,LISTA[pair]); names=[]; Rs=[R]
        for i,g in enumerate(cls):
            names.append(class_lemma(i,g,'(%s) && (%s)'%(Rs[-1],body(pair,g))))
            Rs.append('(%s) && !(%s)'%(Rs[-1],body(pair,g)))
        L.extend(decl('%s_left'%tag, bc2(PALL,'false','fun d x y => %s'%Rs[-1],idn)))
        acc='%s_left'%tag
        for i in range(len(cls)-1,-1,-1):
            L.append('theorem %s_r%d : %s := joinSplit %s %s'%(tag,i,bc2(PALL,'false','fun d x y => %s'%Rs[i],idn),names[i],acc)); acc='%s_r%d'%(tag,i)
        L.append('theorem %s_stmt : %s := %s'%(tag,stmt(item),acc))
    return L
def ax(name,st): return ['axiom %s : %s'%(name,st)]
def dec(name,st): return ['set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in','theorem %s : %s := by decide +kernel'%(name,st)]
def case_file(k,ns,decl):
    L=['import PEqualNP.Outside.L_meta_45600','namespace %s'%ns,'open %s'%NS,HELPERS]
    body_=[]
    for j,it in enumerate(CASES[k]): body_+=gen_item(it,'k%d_%d'%(k+1,j),decl)
    # memory: the heaviest piece of bucket (x0,x1) must be the first declaration of its file
    first={0:'k1_0_c02_or_or',1:'k2_0_c24_or_or'}.get(k)
    if first:
        idx=[i for i,l in enumerate(body_) if l.startswith('theorem %s :'%first) or l.startswith('axiom %s :'%first)]
        assert len(idx)==1, (k,idx)
        i=idx[0]; lo=i-2 if body_[i].startswith('theorem') else i
        blk=body_[lo:i+1]; del body_[lo:i+1]; body_=blk+body_
    L+=body_
    L.append('theorem case%d : %s := %s'%(k+1,case_stmt(k),'k%d_0_stmt'%(k+1) if len(CASES[k])==1 else '⟨'+', '.join('k%d_%d_stmt'%(k+1,j) for j in range(len(CASES[k])))+'⟩'))
    L.append('end %s'%ns)
    return '\n'.join(L)+'\n'
if __name__=='__main__':
    # skeleton: all 12 cases with pieces as axioms
    L=['import PEqualNP.Outside.L_meta_45600','namespace Skeleton','open %s'%NS,HELPERS]
    for k in range(12):
        for j,it in enumerate(CASES[k]): L+=gen_item(it,'k%d_%d'%(k+1,j),ax)
        L.append('theorem case%d : %s := %s'%(k+1,case_stmt(k),'k%d_0_stmt'%(k+1) if len(CASES[k])==1 else '⟨'+', '.join('k%d_%d_stmt'%(k+1,j) for j in range(len(CASES[k])))+'⟩'))
    L.append('end Skeleton')
    open(S+'/asm/Skeleton.lean','w').write('\n'.join(L)+'\n')
    for k in (5,6):
        open(S+'/asm/CaseProof%d.lean'%(k+1),'w').write(case_file(k,'CaseProof%d'%(k+1),dec))
    # cases.txt
    T=['L-meta-79764: the 12 case statements (closed engine equations over the definitions of merged PEqualNP.Outside.L_meta_45600).',
       'Assembly.lean (imports only PEqualNP.Outside.L_meta_45600) proves the exact L-meta-79764 value statement from these 12 hypotheses.',
       'Kernel seconds are our measurements for a proof by pieces (one decide +kernel per piece, joined with bc2Join); wires: x %% %d residues'%PR,'']
    for k in range(12):
        t=sum(secs(it)[0] for it in CASES[k]); n=sum(secs(it)[1] for it in CASES[k])
        desc=[]
        for it in CASES[k]:
            kind,pair=it
            desc.append({'W':'whole bucket (x%s,x%s), id %d','A':'bucket (x%s,x%s), id %d: unary moves + listed second-gate classes','B':'bucket (x%s,x%s), id %d: all second gates outside the listed classes'}[kind]%(pair[0],pair[1],PAIRS[pair][0]))
        T.append('CASE %d  (about %.0f s kernel in %d heavy pieces; %s)'%(k+1,t,n,'; '.join(desc)))
        T.append(case_stmt(k,True)); T.append('')
    open(S+'/cases.txt','w').write('\n'.join(T)+'\n')
    # Assembly.lean
    glue=open(S+'/Glue.lean').read()
    ids=[PAIRS[p][0] for p in sorted(PAIRS)]
    A=['import PEqualNP.Outside.L_meta_45600','namespace PEqualNP.Outside.A_meta_79764','open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_45600','']
    A.append('''theorem emB (b : Bool) : true = (b || !b) := by cases b <;> rfl
theorem chkOfParts (P2 : Bool → ℕ → ℕ → Bool) (H : ℕ)
    (hA : BinarySearch.binaryCheck2 rkDef (fun _ => true) true P2 [] (pr cut3 0) 0 13 0 H 1 = false)
    (hB : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => !(P2 d x y)) [] (pr cut3 0) 0 13 0 H 1 = false) :
    BinarySearch.chk [] (pr cut3 0) 0 13 0 H 1 = false :=
  ((BinarySearch.binaryCheck_all [] (pr cut3 0) 0 13 0 H 1).symm.trans
    ((BinarySearch.binaryCheck2_all rkDef (fun _ => true) [] (pr cut3 0) 0 12 0 H 1).symm.trans
      (BinarySearch.bc2Join (M := true) (M1 := true) (M2 := false) (U := fun _ _ _ => true) rfl (fun d x y => emB (P2 d x y)) hA hB)))
''')
    # glue core (F, F_target, lower, upper) from Glue.lean
    core=glue.split('def F ')[1].split('theorem value')[0]
    A.append('def F '+core)
    order=[]  # M list order: light then ids in bucket order
    A.append('def caseM : List (ℕ × ℕ) := [(13152496021467, 1), '+', '.join('(2 ^ %d, 1)'%i for i in ids)+']')
    A.append('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem caseM_full : mFull caseM = true := by decide +kernel')
    A.append('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem light : BinarySearch.chk [] (pr cut3 0) 0 13 0 13152496021467 1 = false := by decide +kernel')
    hyps='\n'.join('    (h%d : %s)'%(k+1,case_stmt(k)) for k in range(12))
    # where each bucket's chk comes from
    src={}
    for k in range(12):
        for j,it in enumerate(CASES[k]):
            kind,pair=it
            proj='h%d'%(k+1) if len(CASES[k])==1 else 'h%d.%d'%(k+1,j+1)
            src.setdefault(pair,{})[kind]=proj
    lines=[]
    for p in sorted(PAIRS):
        if 'W' in src[p]: lines.append('  · exact %s'%src[p]['W'])
        else: lines.append('  · exact chkOfParts _ _ %s %s'%(src[p]['A'],src[p]['B']))
    A.append('theorem value_of_cases\n'+hyps+' :\n    HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752316611881096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧\n    ∀ t, HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752316611881096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t := by\n  refine ⟨upper, lower caseM caseM_full ?_⟩\n  intro p hp\n  simp only [caseM, List.mem_cons, List.not_mem_nil, or_false] at hp\n  rcases hp with '+' | '.join(['rfl']*16)+'\n  · exact light\n'+'\n'.join(lines))
    A.append('end PEqualNP.Outside.A_meta_79764')
    open(S+'/asm/Assembly.lean','w').write('\n'.join(A)+'\n')
    import os
    for f in ['asm/Skeleton.lean','asm/CaseProof6.lean','asm/CaseProof7.lean','asm/Assembly.lean','cases.txt']: print(f, os.path.getsize(S+'/'+f))
