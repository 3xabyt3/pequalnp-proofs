/-- PHP(P, H) as clauses `(positive variables, negative variables)` (variable `p * H + h + 1` =
pigeon `p` in hole `h`), in the order of `gen_php.py`: one "pigeon in some hole" clause per pigeon,
then for every hole `h` and pigeons `p < q` the clause `¬x(p,h) ∨ ¬x(q,h)`. -/
def phpCnf (P H : Nat) : List (List Nat × List Nat) :=
  (List.range P).map (fun p => ((List.range H).map (fun h => p * H + h + 1), [])) ++
  (List.range H).flatMap (fun h => (List.range P).flatMap (fun p =>
    ((List.range P).filter (fun q => p < q)).map (fun q => ([], [p * H + h + 1, q * H + h + 1]))))
