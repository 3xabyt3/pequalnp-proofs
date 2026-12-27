# fin7_fg_dfs.c — exact search for the Fin 7 "F G = 2^|s|" Moebius pieces

Decides whether integer functions F, G on subsets of a 7-set exist with F(s) G(s) = 2^|s|, F of degree <= 3,
G of degree <= 4 (all 4-face alternating sums of F and 5-face sums of G vanish), 3 | F(s) + F(s^c),
9 | Q{i,j} - 3(F{i} + F{j} + F{i,j}) (Q = F + F(complement)), a given singleton table (F{i}, F({i}^c)), F(empty) = 1, F(univ) = -1.

Branches F on sets of size 2 and 3 and Q{i,j}; prunes with: values ±2^a (a <= |s|) on s and s^c; Q of degree <= 2;
H = G - G(complement) of degree <= 3 (4-face sums of 2^|s|/F(s) - 2^(7-|s|)/F(s^c) vanish); G 5-faces.

Build: `gcc -O2 -o fin7_fg_dfs fin7_fg_dfs.c`
Run:   `./fin7_fg_dfs a0 b0 a1 b1 ... a6 b6` with (a_i, b_i) = (F{i}, F({i}^c)); env:
  NSTEPS=20 stop after the first 5 coordinates (a sub-cube lemma); SYMD=10 lex-leader symmetry on coordinates 0..3
  (only when they carry the same table); SPLITD=d RANGE=lo:hi = run only the depth-d subtrees lo..hi-1; NOH=1 drop the
  H prune; TGF=file (128 target values) traces one F through the checks; DC=1 prints per-step node counts.
Output: WITNESS lines (full F, all hypotheses re-checked) and `DONE ... leaves L witnesses W`.

Example (the 5-coordinate lemma: coordinates 0..3 = F{i}=1, F({i}^c)=-1, coordinate 4 = (2, 4)):
  SYMD=10 NSTEPS=20 ./fin7_fg_dfs 1 -1 1 -1 1 -1 1 -1 2 4 -1 -2 -1 -2   ->  leaves 0 (no admissible F), ~22 s.
