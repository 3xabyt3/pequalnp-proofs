# glue for e70e27069809 ('478-cell residual cost', 106 cases): writes lean/tail.lean (namespace Q = mc_gen output)
import json
ns = 'Q'
tmpl = open('lean/proof_template.txt').read()
assert tmpl.count('  sorry') == 1
head = tmpl[:tmpl.rindex(':= by')]
cases = json.load(open('cases.json'))
req = "[744974922,743892521,1035857787,354982048,1022868975,710265962,708030025,997718971,313274656,1005514479,934803198,931098109,922673115,543229472,937163631,796835710,788396797,803993083,0,801071023,519827390,535289725,534724347,137511008,528349135]"
assert req in head
S16 = '{2,4,7,9,10,11,12,14,15,16,17,19,20,21,22,24}'
assert f'A ⊆ {S16}' in head
L12 = [10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24]
for A in cases:
    assert A[0] == 4 and A[1:] == sorted(A[1:]) and all(x in L12 for x in A[1:])
Mrows = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def cmask(A):
    c = (1 << 30) - 1
    for i in A: c &= ~Mrows[i]
    return c & ((1 << 30) - 1)
rmL = '[' + ','.join(str(sum(1 << i for i in A)) for A in cases) + ']'
cmL = '[' + ','.join(str(cmask(A)) for A in cases) + ']'
assert all(bin(cmask(A)).count('1') == 11 for A in cases)
triL = '[' + ', '.join('(' + ','.join(map(str, A[1:])) + ')' for A in cases) + ']'
tail = f'''
namespace QG
open AG25C

def MF : List ℕ := {ns}.m

def CF (X : Finset (Fin 25)) : Finset (Fin 30) :=
  Finset.univ.filter fun j => ∀ i ∈ X, (MF.getD i.val 0).testBit j.val = false

def RQF : List ℕ := {req}

def EF : Finset (Fin 25 × Fin 30) :=
  (Finset.univ : Finset (Fin 25 × Fin 30)).filter (fun x => (RQF.getD x.1.val 0).testBit x.2.val = true)

def L12 : List (Fin 25) := {json.dumps(L12).replace(' ', '')}

/-- the {len(cases)} cases {{4, a, b, c}} (a < b < c), in table order -/
def tri : List (Fin 25 × Fin 25 × Fin 25) := {triL}

/-- case k as a row set -/
def cs (k : ℕ) : Finset (Fin 25) := let t := tri.getD k (0, 0, 0); {{4, t.1, t.2.1, t.2.2}}

theorem hlen : tri.length = {ns}.NK := by decide +kernel

set_option maxRecDepth 100000 in
theorem hL12 : ∀ x : Fin 25, x ∈ ({S16} : Finset (Fin 25)) → x ≠ 4 → x ≠ 2 → x ≠ 7 → x ≠ 9 →
    x ∈ L12 := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 100000 in
theorem hcase : ∀ a ∈ L12, ∀ b ∈ L12, ∀ c ∈ L12, a < b → b < c → (CF {{4, a, b, c}}).card = 11 →
    (a, b, c) ∈ tri := by decide +kernel

def rmL : List ℕ := {rmL}
def cmL : List ℕ := {cmL}

set_option maxRecDepth 100000 in
theorem hrm : ∀ k < {ns}.NK, ∀ i : Fin 25, i ∈ cs k ↔ (rmL.getD k 0).testBit i.val = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hcm : ∀ k < {ns}.NK, ∀ j : Fin 30, j ∈ CF (cs k) ↔ (cmL.getD k 0).testBit j.val = true := by
  decide +kernel

theorem tot_form (f : Fin 25 × Fin 30 → ℕ) (S : Finset (Fin 25)) (rm cm : ℕ)
    (hS : ∀ i : Fin 25, i ∈ S ↔ rm.testBit i.val = true)
    (hC : ∀ j : Fin 30, j ∈ CF S ↔ cm.testBit j.val = true) :
    ∑ x ∈ EF \\ (S ×ˢ CF S), f x = ∑ i : Fin 25, ∑ j : Fin 30,
      if ((RQF.getD i.val 0).testBit j.val && !(rm.testBit i.val && cm.testBit j.val)) = true
      then f (i, j) else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun i j => if ((RQF.getD i.val 0).testBit j.val &&
      !(rm.testBit i.val && cm.testBit j.val)) = true then f (i, j) else 0)]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [EF, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, hS, hC,
    Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases ha : rm.testBit x.1.val = true
    · right; by_contra hb; exact h2 ⟨ha, by simpa using hb⟩
    · left; simpa using ha
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨ha, hb⟩
    rcases h2 with h | h <;> simp_all

set_option maxRecDepth 100000 in
theorem hzero : ∀ k < {ns}.NK, {ns}.T k 4 2 = 0 := by decide +kernel
'''
# totals: chunks of 16 cases per theorem (kernel memory is released between theorems)
CH = 16
chunks = [(s, min(s + CH, len(cases))) for s in range(0, len(cases), CH)]
for t, (s, e) in enumerate(chunks):
    tail += f'''
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem htotN{t} : ∀ k, {s} ≤ k → k < {e} →
    10230 < ∑ i : Fin 25, ∑ j : Fin 30, if ((RQF.getD i.val 0).testBit j.val &&
      !((rmL.getD k 0).testBit i.val && (cmL.getD k 0).testBit j.val)) = true then {ns}.T k i j.val else 0 := by
  decide +kernel

theorem htot{t} : ∀ k, {s} ≤ k → k < {e} →
    10230 < ∑ x ∈ EF \\ (cs k ×ˢ CF (cs k)), {ns}.T k x.1 x.2.val := by
  intro k h1 h2
  have hk : k < {ns}.NK := by simp only [{ns}.NK]; omega
  rw [tot_form (fun x => {ns}.T k x.1 x.2.val) (cs k) (rmL.getD k 0) (cmL.getD k 0) (hrm k hk) (hcm k hk)]
  exact htotN{t} k h1 h2
'''
tail += '''
theorem htot : ∀ k < ''' + f'{ns}.NK' + ''', 10230 < ∑ x ∈ EF \\ (cs k ×ˢ CF (cs k)), ''' + f'{ns}.T k x.1 x.2.val := by\n  intro k hk\n'
for t, (s, e) in enumerate(chunks):
    tail += f'  by_cases h{t} : k < {e}\n  · exact htot{t} k (by omega) h{t}\n'
tail += f'  exact absurd hk (by simp only [{ns}.NK]; omega)\n'
tail += f'''
theorem allF (k : ℕ) (hk : k < {ns}.NK) (Z : Finset (Fin 25)) :
    (∑ j ∈ CF Z, ∑ i ∈ Z, {ns}.T k i j.val) ≤ 1023 := by
  obtain ⟨S, hSd⟩ : ∃ S : Finset (Fin 25), S = Finset.univ.filter fun i => CF Z ⊆ CF {{i}} := ⟨_, rfl⟩
  have hmemS : ∀ i, i ∈ S ↔ CF Z ⊆ CF {{i}} := by
    intro i
    rw [hSd, Finset.mem_filter]; simp
  have hsub : Z ⊆ S := by
    intro i hi
    rw [hmemS]
    intro j hj
    simp only [CF, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro i' hi'
    rw [Finset.mem_singleton] at hi'
    subst hi'
    exact hj _ hi
  have hcS : CF S = CF Z := by
    ext j
    simp only [CF, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i hi; exact h i (hsub hi)
    · intro h i hi
      have hj : j ∈ CF Z := by simp only [CF, Finset.mem_filter, Finset.mem_univ, true_and]; exact h
      have := (hmemS i).1 hi hj
      simp only [CF, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this i (Finset.mem_singleton_self i)
  have hclosed : ∀ i : Fin 25, CF S ⊆ CF {{i}} → i ∈ S := by
    intro i hi
    rw [hcS] at hi
    exact (hmemS i).2 hi
  have hc := {ns}.closed_sub S hclosed
  have hcap : {ns}.cap k = 1023 := by
    have : ∀ k < {ns}.NK, {ns}.cap k = 1023 := by decide +kernel
    exact this k hk
  have hS : (∑ j ∈ CF S, ∑ i ∈ S, {ns}.T k i j.val) ≤ 1023 := by
    rw [show (∑ j ∈ CF S, ∑ i ∈ S, {ns}.T k i j.val) = ∑ e ∈ S ×ˢ CF S, {ns}.T k e.1 e.2.val from
      (Finset.sum_product_right (s := S) (t := CF S) (f := fun e => {ns}.T k e.1 e.2.val)).symm]
    exact hcap ▸ ({ns}.closure_sum k hk (fun e => {ns}.T k e.1 e.2.val) (fun e => le_refl _) S hc.1 hc.2
      (S ×ˢ CF S) (fun x hx => hx))
  rw [hcS] at hS
  refine le_trans ?_ hS
  apply Finset.sum_le_sum; intro j _
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

theorem sort3 (x y z : Fin 25) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c : Fin 25, a < b ∧ b < c ∧ ({{x, y, z}} : Finset (Fin 25)) = {{a, b, c}} := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, by ext; simp; tauto⟩
  · exact absurd (lt_trans h1 h3) (not_lt.2 h2.le)
  · exact ⟨z, x, y, h2, h1, by ext; simp; tauto⟩
  · exact ⟨y, x, z, h1, h2, by ext; simp; tauto⟩
  · exact absurd (lt_trans h3 h1) (not_lt.2 h2.le)
  · exact ⟨y, z, x, h3, h2, by ext; simp; tauto⟩
  · exact ⟨z, y, x, h3, h1, by ext; simp; tauto⟩

end QG

{head}:= by
  intro M Z required E cols rect A h9 h7 hA h2 h4 h3 h0
  have hB : (A.erase 4).card = 3 := by rw [Finset.card_erase_of_mem h4, hA.1]
  obtain ⟨x, y, z, hxy, hxz, hyz, hBe⟩ := Finset.card_eq_three.1 hB
  obtain ⟨a, b, c, hab, hbc, habc⟩ := QG.sort3 x y z hxy hxz hyz
  have hAe : A = ({{4, a, b, c}} : Finset (Fin 25)) := by
    rw [← Finset.insert_erase h4, hBe, habc]
  have hmem : ∀ t ∈ ({{a, b, c}} : Finset (Fin 25)), t ∈ QG.L12 := by
    intro t ht
    have htB : t ∈ A.erase 4 := by rw [hBe, habc]; exact ht
    obtain ⟨ht4, htA⟩ := Finset.mem_erase.1 htB
    exact QG.hL12 t (hA.2.2 htA) ht4 (fun h => h2 (h ▸ htA)) (fun h => h7 (h ▸ htA)) (fun h => h9 (h ▸ htA))
  have hcol : (QG.CF {{4, a, b, c}}).card = 11 := by rw [← hAe]; exact hA.2.1
  have hin := QG.hcase a (hmem a (by simp)) b (hmem b (by simp)) c (hmem c (by simp)) hab hbc hcol
  obtain ⟨k, hk, hkA⟩ := List.mem_iff_getElem.1 hin
  have hkN : k < {ns}.NK := QG.hlen ▸ hk
  have hget : QG.cs k = A := by
    rw [hAe]
    show (let t := QG.tri.getD k (0, 0, 0); ({{4, t.1, t.2.1, t.2.2}} : Finset (Fin 25))) = _
    rw [List.getD_eq_getElem _ _ hk, hkA]
  refine ⟨fun e => {ns}.T k e.1 e.2.val, QG.hzero k hkN, ?_, fun T => ?_⟩
  · have := QG.htot k hkN
    rw [hget] at this
    exact this
  · show (∑ x ∈ T ×ˢ QG.CF T, {ns}.T k x.1 x.2.val) ≤ 1023
    rw [Finset.sum_product_right]
    exact QG.allF k hkN T
'''
open('lean/tail.lean', 'w').write(tail)
print('tail', len(tail), 'chars')
