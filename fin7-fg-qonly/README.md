# fin7-fg-qonly: Q-only exact search for Fin 7 "F G = 2^|s|" Moebius pieces

Q(s) = F(s) + F(s^c) has degree <= 2 (F has degree <= 3; cubic parts cancel) and Q(empty) = F(empty) + F(univ) = 0,
so Q is fixed by the singleton values Q{i} and the 21 pair values Q{i,j}.

* `search_fin7_fg_qonly_dfs.c`: exact DFS over the 21 pair values. Options: Q{i,j} = P +- 2^b (P in {+-1,+-2,+-4}, b <= 5),
  3 | Q, 9 | Q{i,j} - 3(F{i}+F{j}+P). Checks: every triple Q{x,y,z} = Q{x,y}+Q{x,z}+Q{y,z}-Q{x}-Q{y}-Q{z} is +-2^a +-2^b
  (a <= 3, b <= 4) and divisible by 3; row sums sum_{j != i} Q{i,j} = 3 Q{i} + sum_j Q{j} (with min/max pruning).
  Build: `gcc -O2 -o qonly search_fin7_fg_qonly_dfs.c`. Run: `./qonly F0 F0c F1 F1c ... F6 F6c` (14 ints = (F{i}, F({i}^c))).
  Env: `SYM0=1` sorts (Q{0,j}, Q{1,j}) for j = 3..6 (only when 3..6 carry the same singleton data); `DUMPALL=1` prints every
  solution as a 7x7 matrix (49 ints after `SOL`).
* `search_fin7_fg_moebius_dfs_qfix.c`: full exact DFS (value shapes, F 4-faces, H = G - G o compl degree <= 3, G 5-faces)
  with every pair Q fixed: `QFIX="<49 ints>" ./dfsq <14 ints>`; `NSTEPS=k` stops after k steps.
* `handproof_check.py`: checks the hand proof of the case F({0}^c) = F({1}^c) = -32 (pair option sets, the "at most two
  -30" lemma, rows 0/1 and the triples {0,1,2}, {0,1,i}); prints 0 survivors.

Example (F({0}^c) = -32, F{1} = 2): `./qonly 2 -32 2 -32 -1 -2 1 -1 1 -1 1 -1 1 -1` -> 0 solutions (196 nodes);
`SYM0=1 DUMPALL=1 ./qonly 2 -32 2 4 -1 16 1 -1 1 -1 1 -1 1 -1` -> 1,496 solutions, each killed by the fixed-Q DFS.
No Lean output (C/Python search tools only).
