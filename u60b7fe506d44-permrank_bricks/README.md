# permrank_bricks (w5 2026-12-26, unit 60b7fe506d44: R_F11(5) >= 4)
Lean 4 + Mathlib bricks for 'sgn on S_n is a sum of R product terms c_r * prod_i S r i (σ i)' statements (R_K(n), Hadamard-masked determinants).
- PermRankBricks.lean (namespace PermRank; compiles alone with `import Mathlib`, a few seconds):
  - one_term_S3 (2 ≠ 0, e ≠ 0): one product term is never e * sgn on S_3 (parity: the 3 even and the 3 odd permutations cover every cell once).
  - restrict_row0: an R-term identity on S_(n+1) restricts on the coset σ 0 = p to an R-term identity for (±1) * sgn on S_n
    (weights c r * S r 0 p, matrices S r i.succ (swap 0 p j.succ); via Equiv.Perm.decomposeFin).
  - relabel_rows: identity for S gives one for S r (π a) b with weights c r * sign π (move any row to row 0).
  Together: a zero entry S r i j = 0 kills term r on the coset σ i = j (zero lemma).
- restrict_split_example.lean: certified split glue 'S_5 rep with a zero entry | zero-free 3-term rep of sgn on S_4' (σ 0 = 0 coset).
Missing for 60b7fe506d44: R_F11(4) >= 3 in Lean (zero-free part: Groebner {1} in char 11, no certificate yet) and the transfer step of hub result 65e94ef75d1d.
