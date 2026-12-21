#!/usr/bin/env python3
"""End-to-end demo: reduce unit ddbae96fc841 (220 R0 x 9 p = 1980 cases) to TWO obligations
Obl 2, Obl 3 (R 0 = {0,1,5}, R 1 = {q}) by a frame argument in Lean:
  g1[x]: x -> 0 ; g2[y]: 0 -> 0, y -> 1 ; g3[w]: 0,1 fixed, w -> 5 (w off line {0..4});
  g4[q]: stabiliser of {0,1,5} moving q into {2, 3}.
69 + 9 explicit maps, each checked by decide.  python3 -I demo_ddbae.py STMT OUT.lean
"""
import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ag25sym import *

HERE = os.path.dirname(os.path.abspath(__file__))


def L(xs):
    return '[' + ','.join(map(str, xs)) + ']'


def aut_def(name, g):
    return ('def %s : Aut MT := Aut.ofLists MT %s %s %s %s (by decide +kernel)\n'
            % (name, L(g.s), L(g.si), L(g.t), L(g.ti)))


def main(stmt_file, out):
    A = automorphisms()
    T0 = [0, 1, 5]
    ident = [g for g in A if g.is_id()][0]
    g1 = [next(g for g in A if g.s[x] == 0) for x in range(25)]
    g2 = [ident] + [next(g for g in A if g.s[0] == 0 and g.s[y] == 1) for y in range(1, 25)]
    line01 = mk(range(5))
    g3 = []
    for w in range(25):
        if line01 >> w & 1:
            g3.append(ident)
        else:
            g3.append(next(g for g in A if g.s[0] == 0 and g.s[1] == 1 and g.s[w] == 5))
    Q9 = [2, 3, 4, 10, 14, 15, 18, 20, 22]
    S3 = stabiliser([Rows(mk(T0))])
    reps, assign = orbit_reduce([Row(q) for q in Q9], S3)
    QREPS = [Q9[r] for r in reps]
    g4 = [ident] * 25
    for q, (r, g) in zip(Q9, assign):
        g4[q] = g
    stmt = open(stmt_file).read().strip()
    o = []
    o.append(open(os.path.join(HERE, 'Sym.lean')).read().replace('end AG25Sym', ''))
    o.append('\nset_option maxRecDepth 100000\n\n')
    o.append('def MT : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,'
             '76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,'
             '285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]\n\n')
    # maps (deduplicated)
    names = {}
    def nm(g):
        k = g.key()
        if k not in names:
            names[k] = 'gA%d' % len(names)
            o.append(aut_def(names[k], g))
        return names[k]
    l1 = [nm(g) for g in g1]
    l2 = [nm(g) for g in g2]
    l3 = [nm(g) for g in g3]
    l4 = [nm(g) for g in g4]
    o.append('\ndef G1 : List (Aut MT) := %s\n' % L(l1))
    o.append('def G2 : List (Aut MT) := %s\n' % L(l2))
    o.append('def G3 : List (Aut MT) := %s\n' % L(l3))
    o.append('def G4 : List (Aut MT) := %s\n' % L(l4))
    o.append(re.sub(r'\bM\b', 'MT', DEMO_TAIL).replace('QREPS', L(QREPS)).replace('Q9L', L(Q9)).replace('STMT', stmt))
    open(out, 'w').write(''.join(o))
    print('maps', len(names), 'reps', QREPS, 'written', out)


DEMO_TAIL = r'''
def gg (G : List (Aut M)) (x : Fin 25) : Aut M := G.getD x.val (Aut.id M)

theorem g1_spec : ∀ x : Fin 25, (gg G1 x).s x = 0 := by decide +kernel
theorem g2_spec : ∀ y : Fin 25, y ≠ 0 → (gg G2 y).s 0 = 0 ∧ (gg G2 y).s y = 1 := by decide +kernel
theorem g3_spec : ∀ w : Fin 25, w ≠ 0 → w ≠ 1 → (cols M {0, 1, w}).card = 15 →
    (gg G3 w).s 0 = 0 ∧ (gg G3 w).s 1 = 1 ∧ (gg G3 w).s w = 5 := by decide +kernel
theorem q9_spec : ∀ q : Fin 25, q ∉ ({0, 1, 5} : Finset (Fin 25)) →
    (∃ j : Fin 30, ¬ zz M q j ∧ 2 ≤ (({0, 1, 5} : Finset (Fin 25)).filter fun i => ¬ zz M i j).card) →
    q ∈ (Q9L : List (Fin 25)) := by decide +kernel
theorem g4_spec : ∀ q ∈ (Q9L : List (Fin 25)),
    actR (gg G4 q) {0, 1, 5} = {0, 1, 5} ∧ (gg G4 q).s q ∈ (QREPS : List (Fin 25)) := by decide +kernel

/-- the per-representative obligation (pins `0 ∉ R 0`, `1 ∈ R 0` dropped: full-group transport) -/
def Obl (q : Fin 25) : Prop :=
  ∀ R : Fin 14 → Finset (Fin 25),
    (∀ k, (R k).Nonempty ∧ (cols M (R k)).Nonempty ∧ closed M (R k)) →
    (∀ i j, zz M i j → ∃ k, i ∈ R k ∧ j ∈ cols M (R k)) →
    R 0 = {0, 1, 5} → R 1 = {q} → False

def Good (R : Fin 14 → Finset (Fin 25)) : Prop :=
  (∀ k, (R k).Nonempty ∧ (cols M (R k)).Nonempty ∧ closed M (R k)) ∧
  (∀ i j, zz M i j → ∃ k, i ∈ R k ∧ j ∈ cols M (R k))

/-- the case data that survives transport -/
def Inv (R : Fin 14 → Finset (Fin 25)) (p : Fin 25) : Prop :=
  Good R ∧ (R 0).card = 3 ∧ (cols M (R 0)).card = 15 ∧ R 1 = {p} ∧ p ∉ R 0 ∧
  ∃ j : Fin 30, ¬ zz M p j ∧ 2 ≤ ((R 0).filter fun i => ¬ zz M i j).card

theorem inv_act (a : Aut M) (R : Fin 14 → Finset (Fin 25)) (p : Fin 25) (h : Inv R p) :
    Inv (fun k => actR a (R k)) (a.s p) := by
  obtain ⟨⟨hk, hc⟩, h3, h15, h1, hp, j, hj, hj2⟩ := h
  refine ⟨⟨fam_closed_act a R hk, fam_cover_act a R hc⟩, ?_, ?_, ?_, ?_, a.t j, ?_, ?_⟩
  · simpa [card_act] using h3
  · rw [cols_act]; simpa [actC] using h15
  · simp only [h1, actR, Finset.map_singleton, Equiv.coe_toEmbedding]
  · simpa [mem_act] using hp
  · rwa [a.hz]
  · show 2 ≤ ((actR a (R 0)).filter fun i => ¬ zz M i (a.t j)).card
    rw [card_filter_act]; exact hj2

theorem actR_three (a : Aut M) (x y w : Fin 25) :
    actR a {x, y, w} = {a.s x, a.s y, a.s w} := by
  simp [actR, Finset.map_insert, Finset.map_singleton]

theorem core (hobl : ∀ q ∈ (QREPS : List (Fin 25)), Obl q)
    (R : Fin 14 → Finset (Fin 25)) (p : Fin 25) (h : Inv R p) : False := by
  -- step 1: some x ∈ R 0 goes to 0
  obtain ⟨x, hx⟩ : (R 0).Nonempty := Finset.card_pos.1 (by rw [h.2.1]; norm_num)
  have h1 := inv_act (gg G1 x) R p h
  set R1 := fun k => actR (gg G1 x) (R k) with hR1
  have h0in : (0 : Fin 25) ∈ R1 0 := by
    rw [← g1_spec x]; exact (mem_act _ _ _).2 hx
  -- step 2: some y ∈ R1 0, y ≠ 0, goes to 1
  obtain ⟨y, hy⟩ : ((R1 0).erase 0).Nonempty := by
    apply Finset.card_pos.1; rw [Finset.card_erase_of_mem h0in, h1.2.1]; norm_num
  have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
  have hyR := Finset.mem_of_mem_erase hy
  have h2 := inv_act (gg G2 y) R1 _ h1
  set R2 := fun k => actR (gg G2 y) (R1 k) with hR2
  have h0in2 : (0 : Fin 25) ∈ R2 0 := by
    rw [← (g2_spec y hy0).1]; exact (mem_act _ _ _).2 h0in
  have h1in2 : (1 : Fin 25) ∈ R2 0 := by
    rw [← (g2_spec y hy0).2]; exact (mem_act _ _ _).2 hyR
  -- step 3: R2 0 = {0, 1, w}, w ↦ 5
  obtain ⟨w, hw⟩ : (((R2 0).erase 0).erase 1).Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by decide, h1in2⟩),
      Finset.card_erase_of_mem h0in2, h2.2.1]; norm_num
  have hw1 : w ≠ 1 := Finset.ne_of_mem_erase hw
  have hw0 : w ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
  have hwR := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
  have hR20 : R2 0 = {0, 1, w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact h0in2
      · exact h1in2
      · exact hwR
    · rw [h2.2.1, Finset.card_insert_of_notMem (by simp [hw0.symm]),
        Finset.card_insert_of_notMem (by simp [hw1.symm]), Finset.card_singleton]
  have hc15 : (cols M {0, 1, w}).card = 15 := by rw [← hR20]; exact h2.2.2.1
  obtain ⟨e0, e1, e5⟩ := g3_spec w hw0 hw1 hc15
  have h3 := inv_act (gg G3 w) R2 _ h2
  set R3 := fun k => actR (gg G3 w) (R2 k) with hR3
  have hR30 : R3 0 = {0, 1, 5} := by
    simp only [hR3]; rw [hR20, actR_three, e0, e1, e5]
  -- step 4: q := image of p lies in Q9; move it into QREPS inside the stabiliser of {0,1,5}
  set q := (gg G3 w).s ((gg G2 y).s ((gg G1 x).s p)) with hq
  obtain ⟨hgood, _, _, hq1, hqn, hqj⟩ := h3
  rw [hR30] at hqn hqj
  have hq9 := q9_spec q hqn hqj
  obtain ⟨hst, hrep⟩ := g4_spec q hq9
  have h4 := inv_act (gg G4 q) R3 q ⟨hgood, by rw [hR30]; decide, by rw [hR30]; decide, hq1,
    by rw [hR30]; exact hqn, by rw [hR30]; exact hqj⟩
  exact hobl _ hrep (fun k => actR (gg G4 q) (R3 k)) h4.1.1 h4.1.2
    (by show actR (gg G4 q) (R3 0) = _; rw [hR30, hst]) h4.2.2.2.1

theorem ddbae96fc841_of_reps (hobl : ∀ q ∈ (QREPS : List (Fin 25)), Obl q) :
STMT := by
  intro M' z R h0 C hk hcov h3 h15 p h1 hp hl2 _ _ _
  exact core hobl R p ⟨⟨hk, hcov⟩, h3, h15, h1, hp, hl2⟩

end AG25Sym
'''

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
