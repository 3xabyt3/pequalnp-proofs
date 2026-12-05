"""Generator for the L-lib-22379 multi-part proof (engine: L_meta_131354 on main).
gen.py K plan.json outdir [inline]   -- plan: {"BB":[[start,count|null],...],"BU":...,"UB":...,"UU":...}; count null = to the end
With 'inline' each file carries the full text of main's L_meta_131354 instead of importing it (local testing without an olean)."""
import sys,json,re,os
K=int(sys.argv[1]); plan=json.load(open(sys.argv[2])); out=sys.argv[3]; inline=len(sys.argv)>4 and sys.argv[4]=='inline'
HERE=os.path.dirname(os.path.abspath(__file__))
MAIN=open(HERE+'/main/PEqualNP/Outside/L_meta_131354.lean').read()
A='PEqualNP.Outside.L_meta_131354_aux'
T=18446603901155902855; C=2**64-1; NG=C^T
ones=sum(1 for r in range(64) if T>>r&1); NP=ones*(64-ones); M=hex((1<<NP)-1)
cols=[sum(1<<r for r in range(64) if r>>i&1) for i in range(6)]
INPW=f"(([{', '.join(map(str,cols))}] : List ℕ).map ({A}.mkW ({A}.mkPairs {C} {T} (List.range 64)) []))"
ROOT=f"(⟨0, 0, {INPW}⟩ : {A}.St)"
L1={'B':f"({A}.kidsLB {C} {M} 0 {K-1} {ROOT})",'U':f"({A}.kidsLU {C} {M} 0 {K-1} {ROOT})"}
KID={'B':f"({A}.kidsLB {C} {M} 0 {K-2})",'U':f"({A}.kidsLU {C} {M} 0 {K-2})"}
def L2(n): return f"({L1[n[0]]}.flatMap {KID[n[1]]})"
def REF(k,nu): return f"(fun s : {A}.St => !{A}.noptF {C} {T} {NG} {M} 0 {k} {nu} s.ls s.pz s.ws)"
NU={'BB':K,'BU':K-1,'UB':K-1,'UU':K-2}
def case_stmt(n,a,c):
    core=(f"({L2(n)}.drop {a})" if a>0 else L2(n)) + (f".take {c}" if c is not None else "")
    return f"(({core}).all {REF(K-2,NU[n])}) = true"
TARGET=f"¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) {K})"
HEAD=(MAIN.rstrip('\n')+'\n\n') if inline else 'import PEqualNP.Outside.L_meta_131354\n\n'
HEAD+='set_option Elab.async false\n\n'
OPTS="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
HELP='''theorem take_split {β : Type} (L : List β) (f : β → Bool) (s c1 c2 : ℕ)
    (h1 : ((L.drop s).take c1).all f = true) (h2 : ((L.drop (s + c1)).take c2).all f = true) :
    ((L.drop s).take (c1 + c2)).all f = true := by
  have h2' : (((L.drop s).drop c1).take c2).all f = true := by rwa [List.drop_drop]
  rw [List.take_add, List.all_append, h1, h2']; rfl

theorem take_split0 {β : Type} (L : List β) (f : β → Bool) (c1 c2 : ℕ)
    (h1 : (L.take c1).all f = true) (h2 : ((L.drop c1).take c2).all f = true) :
    (L.take (c1 + c2)).all f = true := by
  rw [List.take_add, List.all_append, h1, h2]; rfl
'''
HELP+=f'''
theorem one_level (cell target ngoal m60 guard k n : ℕ) (L : List {A}.St)
    (h1 : L.all (fun s => !{A}.isGoalW target s.ws) = true)
    (hB : (L.flatMap ({A}.kidsLB cell m60 guard (k + 2))).all
      (fun s => !{A}.noptF cell target ngoal m60 guard (k + 2) (n + 1) s.ls s.pz s.ws) = true)
    (hU : (L.flatMap ({A}.kidsLU cell m60 guard (k + 2))).all
      (fun s => !{A}.noptF cell target ngoal m60 guard (k + 2) n s.ls s.pz s.ws) = true) :
    L.all (fun s => !{A}.noptF cell target ngoal m60 guard (k + 3) (n + 1) s.ls s.pz s.ws) = true :=
  {A}.expand_refute cell target ngoal m60 guard k (n + 1) L h1 hB hU
'''
os.makedirs(out,exist_ok=True)
cases=[]   # (unitname, listname, a, c)
for n in ('BB','BU','UB','UU'):
    for (a,c) in plan[n]: cases.append((f"{n}_{a}",n,a,c))
def piece_core(pa,pc):
    base="LL" if pa==0 else f"(LL.drop {pa})"
    return base+(f".take {pc}" if pc is not None else "")
def fold_open(lst,fn,prefix,bounds,res):
    """pieces prefix0.. over list `lst` covering it from 0 with bounds [(a,c|None)...]; emits proof text of `res : lst.all fn = true`"""
    t=''; m=len(bounds)-1
    if m==0: return f"theorem {res} : ({lst}.all {fn}) = true := {prefix}0\n"
    t+=f"theorem {res} : ({lst}.all {fn}) = true := by\n  have h{m} := {prefix}{m}\n"
    for i in range(m-1,0,-1):
        a,c=bounds[i]
        t+=f"  have h{i} : (({lst}.drop {a}).all {fn}) = true := {A}.all_next {lst} {fn} {a} {c} {prefix}{i} h{i+1}\n"
    t+=f"  exact {A}.all_first {lst} {fn} {bounds[0][1]} {prefix}0 h1\n"
    return t
def kid_bounds(length,cnt):
    if length<=cnt: return [(0,None)]
    b=[(x,cnt) for x in range(0,length,cnt)]
    b[-1]=(b[-1][0],None)
    return b
def part_file(name,n,a,c,sub):
    """sub: list of pieces inside the case. A piece is [start,count] (one decide; count None = to the end of the list)
    or ["deep",i,lenB,lenU,cntB,cntU]: the single state i is refuted through its third-level kids, cntB/cntU kids per decide."""
    ns=f"PEqualNP.Outside.L_lib_22379_part_{name}"; nu=NU[n]
    s=HEAD+f"namespace {ns}\n\n"+f"abbrev LL : List {A}.St := {L2(n)}\nabbrev FF : {A}.St → Bool := {REF(K-2,nu)}\n"
    s+=f"abbrev GB : {A}.St → Bool := {REF(K-3,nu)}\nabbrev GU : {A}.St → Bool := {REF(K-3,nu-1)}\n\n"+HELP+"\n"
    flat=[]
    for j,pc_ in enumerate(sub):
        if pc_[0]=='deep':
            _,i,lenB,lenU,cntB,cntU=pc_
            s+=f"abbrev S{j} : List {A}.St := {piece_core(i,1)}\n"
            s+=f"abbrev KB{j} : List {A}.St := S{j}.flatMap ({A}.kidsLB {C} {M} 0 {K-3})\nabbrev KU{j} : List {A}.St := S{j}.flatMap ({A}.kidsLU {C} {M} 0 {K-3})\n"
            s+=OPTS+f"theorem d{j}g : (S{j}.all (fun s => !{A}.isGoalW {T} s.ws)) = true := by decide +kernel\n"
            for tag,lst,fn,ln,cnt in (('b',f"KB{j}","GB",lenB,cntB),('u',f"KU{j}","GU",lenU,cntU)):
                bd=kid_bounds(ln,cnt)
                for t,(x,cc) in enumerate(bd):
                    core=(lst if x==0 else f"({lst}.drop {x})")+(f".take {cc}" if cc is not None else "")
                    s+=OPTS+f"theorem d{j}{tag}{t} : (({core}).all {fn}) = true := by decide +kernel\n"
                s+=fold_open(lst,fn,f"d{j}{tag}",bd,f"d{j}{tag.upper()}")
            s+=f"theorem piece{j} : (({piece_core(i,1)}).all FF) = true :=\n  one_level {C} {T} {NG} {M} 0 {K-5} {nu-1} S{j} d{j}g d{j}B d{j}U\n"
            flat.append((i,1))
        else:
            pa,pc=pc_
            s+=OPTS+f"theorem piece{j} : (({piece_core(pa,pc)}).all FF) = true := by decide +kernel\n"
            flat.append((pa,pc))
    sub=flat
    s+=f"\ntheorem whole : {case_stmt(n,a,c)} := by\n"
    last=len(sub)-1
    s+=f"  have h{last} := piece{last}\n"
    for i in range(last-1,-1,-1):
        pa,pc=sub[i]
        if c is None:
            if pa==0: s+=f"  have h{i} : (LL.all FF) = true := {A}.all_first LL FF {pc} piece{i} h{i+1}\n"
            else: s+=f"  have h{i} : ((LL.drop {pa}).all FF) = true := {A}.all_next LL FF {pa} {pc} piece{i} h{i+1}\n"
        else:
            tot=a+c-pa
            if pa==0: s+=f"  have h{i} : ((LL.take {tot}).all FF) = true := take_split0 LL FF {pc} {tot-pc} piece{i} h{i+1}\n"
            else: s+=f"  have h{i} : (((LL.drop {pa}).take {tot}).all FF) = true := take_split LL FF {pa} {pc} {tot-pc} piece{i} h{i+1}\n"
    s+=f"  exact h0\n\nend {ns}\n\n"
    s+=f"theorem PEqualNP.Outside.L_lib_22379_part_{name} : {case_stmt(n,a,c)} :=\n  {ns}.whole\n"
    return s
def default_sub(a,c,length=None,step=1):
    if c is None:
        return [(a,None)] if length is None else [(x,min(step,length-x)) for x in range(a,length,step)]+[(length,None)]
    return [(x,min(step,a+c-x)) for x in range(a,a+c,step)]
if __name__=='__main__':
    lens=plan.get('len',{}); subs=plan.get('sub',{})
    for (name,n,a,c) in cases:
        sub=subs.get(name) or default_sub(a,c,lens.get(n))
        open(f"{out}/part_{name}.lean",'w').write(part_file(name,n,a,c,sub))
    # ---------- assembly ----------
    main_lines=MAIN.split('\n')
    i0=[i for i,l in enumerate(main_lines) if l.startswith('section CircP')][0]
    i1=[i for i,l in enumerate(main_lines) if l.startswith('lemma hX_len')][0]
    circ=main_lines[i0+1:i1]
    def rep(prefix,new):
        for i,l in enumerate(circ):
            if l.startswith(prefix): circ[i]=new; return
        raise Exception(prefix)
    rep('def NM : ℕ :=','def NM : ℕ := 64'); rep('def CELL_FULL : ℕ :=',f'def CELL_FULL : ℕ := {C}'); rep('def TARGET_FULL : ℕ :=',f'def TARGET_FULL : ℕ := {T}')
    rep('def allCells :','def allCells : List ℕ := List.range 64'); rep('def oneRow ','def oneRow (r : ℕ) : List Bool := (List.range 6).map (fun i => r.testBit i)')
    rep('def INP_ALL : List ℕ :=','def INP_ALL : List ℕ := ['+', '.join(map(str,cols))+']')
    hidden=sorted(set(re.findall(r'^(?:noncomputable )?(?:def|lemma|theorem|abbrev|structure|inductive) ([A-Za-z_][A-Za-z0-9_\']*)',MAIN[MAIN.index('section CircP'):MAIN.index('end CircP')],re.M)))
    ns='PEqualNP.Outside.L_lib_22379_aux'
    s=HEAD+f"namespace {ns}\n\nopen {A} hiding {' '.join(hidden)}\nopen PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\n\n"+'\n'.join(circ)+'\n'
    s+=f'''lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 6 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 6).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun r => ({T} : ℕ).testBit r)) = TARGET_FULL := by decide +kernel

abbrev inpw6 : List W := {INPW}
abbrev root6 : St := {ROOT}
abbrev M6 : ℕ := {M}
{OPTS}lemma chk6 : checkNode {C} {T} {NG} M6 0 0 {K} [] inpw6 = true := by decide +kernel
{OPTS}lemma roots6 : ((inpw6.sublists.filter (okRoot M6 0 0 {K})).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) = [root6] := by decide +kernel

theorem main_refute (h : ([root6].all {REF(K,K)}) = true) : SubRefute CELL_FULL {K} {K} :=
  prove_submat chk6 (ball_nil) (by rw [roots6]; exact h)

lemma row_ofFn (r : ℕ) : oneRow r = List.ofFn (fun i : Fin 6 => r.testBit i.val) := by
  rfl
set_option maxRecDepth 8000 in
lemma row_index : ∀ r : Fin 64, tableIndex (fun i : Fin 6 => r.val.testBit i.val) = r.val := by decide +kernel

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ {K})
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = ({T} : ℕ).testBit (tableIndex x))
    (hroot : ([root6].all {REF(K,K)}) = true) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 6
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, X_FULL, List.map_map, List.map_map]
    refine congrArg enc (List.map_congr_left ?_)
    intro r hr
    have hr64 : r < 64 := List.mem_range.mp hr
    have h1 := hrep (fun i : Fin 6 => r.testBit i.val)
    rw [row_index ⟨r, hr64⟩, ← row_ofFn] at h1
    exact h1
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 6 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) (le_trans (uCount_le_length C.gates) hs)
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hroot hb

'''
    # level lemmas
    s+=f"abbrev L1B : List St := {L1['B']}\nabbrev L1U : List St := {L1['U']}\n"
    for n in ('BB','BU','UB','UU'): s+=f"abbrev L{n} : List St := {L2(n)}\nabbrev F{n} : St → Bool := {REF(K-2,NU[n])}\n"
    s+=f'''theorem all_single {{α : Type}} (a : α) (f : α → Bool) (h : f a = true) : [a].all f = true := by simp [h]

theorem two_level (cell target ngoal m60 guard k n : ℕ) (r : St)
    (g0 : isGoalW target r.ws = false)
    (g1B : (kidsLB cell m60 guard (k + 3) r).all (fun s => !isGoalW target s.ws) = true)
    (g1U : (kidsLU cell m60 guard (k + 3) r).all (fun s => !isGoalW target s.ws) = true)
    (hBB : (((kidsLB cell m60 guard (k + 3) r).flatMap (kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (n + 2) s.ls s.pz s.ws)) = true)
    (hBU : (((kidsLB cell m60 guard (k + 3) r).flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (n + 1) s.ls s.pz s.ws)) = true)
    (hUB : (((kidsLU cell m60 guard (k + 3) r).flatMap (kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (n + 1) s.ls s.pz s.ws)) = true)
    (hUU : (((kidsLU cell m60 guard (k + 3) r).flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) n s.ls s.pz s.ws)) = true) :
    (!noptF cell target ngoal m60 guard (k + 4) (n + 2) r.ls r.pz r.ws) = true := by
  have h1B := expand_refute cell target ngoal m60 guard k (n + 2) (kidsLB cell m60 guard (k + 3) r) g1B hBB hBU
  have h1U := expand_refute cell target ngoal m60 guard k (n + 1) (kidsLU cell m60 guard (k + 3) r) g1U hUB hUU
  have h0 := expand_refute cell target ngoal m60 guard (k + 1) (n + 2) [r] (by simp [g0])
    (by simpa [List.flatMap] using h1B) (by simpa [List.flatMap] using h1U)
  simpa using h0

{OPTS}lemma g0 : isGoalW {T} root6.ws = false := by decide +kernel
{OPTS}lemma g1B : (L1B.all (fun s => !isGoalW {T} s.ws)) = true := by decide +kernel
{OPTS}lemma g1U : (L1U.all (fun s => !isGoalW {T} s.ws)) = true := by decide +kernel

theorem top (hBB : LBB.all FBB = true) (hBU : LBU.all FBU = true) (hUB : LUB.all FUB = true) (hUU : LUU.all FUU = true) :
    ([root6].all {REF(K,K)}) = true :=
  all_single root6 _ (two_level {C} {T} {NG} M6 0 {K-4} {K-2} root6 g0 g1B g1U hBB hBU hUB hUU)

'''
    hyps=[]; body=''
    for n in ('BB','BU','UB','UU'):
        cs=[(nm,a,c) for (nm,nn,a,c) in cases if nn==n]
        assert cs[0][1]==0 and cs[-1][2] is None and all(cs[i][1]+cs[i][2]==cs[i+1][1] for i in range(len(cs)-1)), n
        for nm,a,c in cs: hyps.append((nm,case_stmt(n,a,c)))
        if len(cs)==1:
            body+=f"  have A{n} : (L{n}.all F{n}) = true := h_{cs[0][0]}\n"
        else:
            body+=f"  have a{n}_{len(cs)-1} : ((L{n}.drop {cs[-1][1]}).all F{n}) = true := h_{cs[-1][0]}\n"
            for i in range(len(cs)-2,0,-1):
                nm,a,c=cs[i]
                body+=f"  have a{n}_{i} : ((L{n}.drop {a}).all F{n}) = true := all_next L{n} F{n} {a} {c} h_{nm} a{n}_{i+1}\n"
            body+=f"  have A{n} : (L{n}.all F{n}) = true := all_first L{n} F{n} {cs[0][2]} h_{cs[0][0]} a{n}_1\n"
    s+="theorem assemble\n"+''.join(f"    (h_{nm} : {st})\n" for nm,st in hyps)+f"    : {TARGET} := by\n"+body
    s+=f'''  have hroot := top ABB ABU AUB AUU
  rintro ⟨C, hf, hs, hr⟩
  exact refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) hs hr hroot

end {ns}

theorem PEqualNP.Outside.L_lib_22379_assembly :
'''+''.join(f"    ({st}) →\n" for nm,st in hyps)+f"    {TARGET} :=\n  {ns}.assemble\n"
    open(f"{out}/assembly.lean",'w').write(s)
    json.dump([(nm,st) for nm,st in hyps],open(f"{out}/statements.json",'w'))
    print(len(cases),'parts; assembly bytes',len(s.encode()),'; largest part bytes',max(os.path.getsize(f"{out}/part_{nm}.lean") for nm,_,_,_ in cases))
