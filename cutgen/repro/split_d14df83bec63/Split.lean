import Mathlib

theorem OG.Split.S7788649cdc4a76112144542e6a927a0b : (let mask : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let cols := fun A : Finset (Fin 25) =>
  Finset.univ.filter fun j : Fin 30 => ∀ i ∈ A, (mask.getD i.val 0).testBit j.val = false
let allowed := fun (i : Fin 25) (j : Fin 30) => (mask.getD i.val 0).testBit j.val = false
let board := Finset.univ.filter fun p : Fin 25 × Fin 30 => allowed p.1 p.2
let cells := fun S : Finset (Fin 25) => S ×ˢ cols S
let A : Finset (Fin 25) := {0,1,5,6,13,23}
let hit := fun S : Finset (Fin 25) => 0 ∈ S ∧ 2 ∈ cols S
let valid := fun L : List (Finset (Fin 25)) =>
  L.length = 14 ∧
  (∀ S ∈ L, 2 ≤ S.card ∧ (cols S).Nonempty ∧ ∀ i : Fin 25, cols S ⊆ cols {i} → i ∈ S) ∧
  (∀ e ∈ board, ∃ S ∈ L, e ∈ cells S) ∧
  ∀ e : Fin 25 × Fin 30, L.countP (fun S => decide (e ∈ cells S)) ≤ 3
let away := fun K : List (Finset (Fin 25)) => ∀ S ∈ K, ¬ hit S
let missed := fun U : Finset (Fin 25) => board \ (cells A ∪ cells U)
let remOK := fun (U : Finset (Fin 25)) (K : List (Finset (Fin 25))) =>
  valid (A :: U :: K) ∧ hit U ∧ away K
∀ U K, remOK U K → U.card = 3 →
  (cols U).card = 14 →
  ∀ S ∈ K, (missed U).card ≤ 12 * (missed U ∩ cells S).card → False) → (let mask : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let cols := fun A : Finset (Fin 25) =>
  Finset.univ.filter fun j : Fin 30 => ∀ i ∈ A, (mask.getD i.val 0).testBit j.val = false
let allowed := fun (i : Fin 25) (j : Fin 30) => (mask.getD i.val 0).testBit j.val = false
let board := Finset.univ.filter fun p : Fin 25 × Fin 30 => allowed p.1 p.2
let cells := fun S : Finset (Fin 25) => S ×ˢ cols S
let A : Finset (Fin 25) := {0,1,5,6,13,23}
let hit := fun S : Finset (Fin 25) => 0 ∈ S ∧ 2 ∈ cols S
let valid := fun L : List (Finset (Fin 25)) =>
  L.length = 14 ∧
  (∀ S ∈ L, 2 ≤ S.card ∧ (cols S).Nonempty ∧ ∀ i : Fin 25, cols S ⊆ cols {i} → i ∈ S) ∧
  (∀ e ∈ board, ∃ S ∈ L, e ∈ cells S) ∧
  ∀ e : Fin 25 × Fin 30, L.countP (fun S => decide (e ∈ cells S)) ≤ 3
let away := fun K : List (Finset (Fin 25)) => ∀ S ∈ K, ¬ hit S
let missed := fun U : Finset (Fin 25) => board \ (cells A ∪ cells U)
let remOK := fun (U : Finset (Fin 25)) (K : List (Finset (Fin 25))) =>
  valid (A :: U :: K) ∧ hit U ∧ away K
∀ U K, remOK U K → U.card = 3 →
  (cols U).card ≠ 14 →
  ∀ S ∈ K, (missed U).card ≤ 12 * (missed U ∩ cells S).card → False) → (let mask : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let cols := fun A : Finset (Fin 25) =>
  Finset.univ.filter fun j : Fin 30 => ∀ i ∈ A, (mask.getD i.val 0).testBit j.val = false
let allowed := fun (i : Fin 25) (j : Fin 30) => (mask.getD i.val 0).testBit j.val = false
let board := Finset.univ.filter fun p : Fin 25 × Fin 30 => allowed p.1 p.2
let cells := fun S : Finset (Fin 25) => S ×ˢ cols S
let A : Finset (Fin 25) := {0,1,5,6,13,23}
let hit := fun S : Finset (Fin 25) => 0 ∈ S ∧ 2 ∈ cols S
let valid := fun L : List (Finset (Fin 25)) =>
  L.length = 14 ∧
  (∀ S ∈ L, 2 ≤ S.card ∧ (cols S).Nonempty ∧ ∀ i : Fin 25, cols S ⊆ cols {i} → i ∈ S) ∧
  (∀ e ∈ board, ∃ S ∈ L, e ∈ cells S) ∧
  ∀ e : Fin 25 × Fin 30, L.countP (fun S => decide (e ∈ cells S)) ≤ 3
let away := fun K : List (Finset (Fin 25)) => ∀ S ∈ K, ¬ hit S
let missed := fun U : Finset (Fin 25) => board \ (cells A ∪ cells U)
let remOK := fun (U : Finset (Fin 25)) (K : List (Finset (Fin 25))) =>
  valid (A :: U :: K) ∧ hit U ∧ away K
∀ U K, remOK U K → U.card = 3 →
  ∀ S ∈ K, (missed U).card ≤ 12 * (missed U ∩ cells S).card → False) := by
  intro h1 h2
  intro mask cols allowed board cells A hit valid away missed remOK
  intro U K q1 q2
  by_cases hc1 : (cols U).card = 14
  · exact h1 U K hc1 q1 q2
  · exact h2 U K (by push_neg at hc1; exact hc1) q1 q2
