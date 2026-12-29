# Tight power-of-two degree pairs: full-set search tools

A tight pair is an exponent table d on the subsets of [n], n = 2a, with 0 <= d S <= |S|, such that F = 2^d and G = 2^(|S| - d) both have multilinear degree <= a. Products d S = |S meet J| with |J| = a have no full set (d X = |X|) of size a + 1.

- `search_pow2_degree_pair_orbit_cpsat.py`: exact CP-SAT search over tables that are constant on the orbits of a permutation group. It uses every Moebius row of size > a for F and G, parity d S + d S^c = a mod 2, and optional pins. Any model is re-checked exactly on all 2^n sets.
  Run: `python3 search_pow2_degree_pair_orbit_cpsat.py --n 10 --a 5 --gen '4 5 6 7 8 9' --gen '0 1 2 3' --pin 1008:6 --time 120`
  Needs OR-tools (`pip install ortools`). Each `--gen` is one generator, written as cycles separated by ';'. Each pin is MASK:VALUE, with bit i of MASK for point i.
  Calibration: `--gen '5 6 7 8 9' --gen '0 1 2 3 4' --pin 992:5` finds the product with J = {5..9}.

No Lean output.
