import Mathlib

theorem OG.S0123456789abcdef0123456789abc582 :
  let initial : Finset (Fin 25) := {0,1,5,6,13,23}
  let zero (i : Fin 25) (j : Fin 30) :=
    if j.val < 25 then i.val % 5 ≠ (j.val / 5 * (i.val / 5) + j.val % 5) % 5
    else i.val / 5 ≠ j.val - 25
  let covers (S : Finset (Fin 25)) (i : Fin 25) (j : Fin 30) := i ∈ S ∧ ∀ x ∈ S, zero x j
  let pins : Finset (Fin 25 × Fin 30) := {(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)}
  let fees : List ℕ := [0,12,15,18,21,24,30,34,40,40,48,54,58,61,64,70,74,80,80,88,94,98,101,104,110,114,120,120,128,134,138]
  let options : List ℕ := [1164,1304,1416,1808,3084,3336,4364,5648,6156,6408,6528,16784,17160,17680,18696,18704,19200,20500,20996,21248,34056,82184,82688,98568,99584,132232,133132,133380,137472,164872,164992,165892,166144,169984,197760,278800,295944,297216,297984,328208,332800,394248,397568,525448,540936,544772,557320,557328,558088,590088,606216,606464,656392,656400,656512,656896,659968,672000,787464,787968,1050888,1051904,1067024,1083648,1148928,1181952,1184768,1246208,1442816,1445888,1573904,1708032,2099464,2099472,2113560,2361352,2492416,2753536,4210952,6292736,16793864,16795904,17302536,17334528,18876672,19398912,20971784]
  let pair := fun n : ℕ =>
    let h := if n < 398 then n else n + 1
    let code := options.getD (h / 10) 0
    let B := Finset.univ.filter fun i : Fin 25 => code.testBit i.val = true
    (B, ((initial ∪ B).sort (· ≤ ·)).getD (h % 10) 0)
  let rest := fun (B : Finset (Fin 25)) (L : Fin 6 → Finset (Fin 25)) (i : Fin 25) =>
    Finset.univ.filter fun j : Fin 30 =>
      (i,j) ∈ pins ∨ (zero i j ∧ ¬ covers initial i j ∧ ¬ covers B i j ∧ ∀ k, ¬ covers (L k) i j)
  let B := (pair 582).1
  let u := (pair 582).2
  ∀ L : Fin 6 → Finset (Fin 25),
  (∀ i ∈ (initial ∪ B).erase u, (rest B L i).card ≤ 1) →
  1568 ≤ ∑ i : Fin 25, fees.getD (rest B L i).card 0 := by
  sorry
