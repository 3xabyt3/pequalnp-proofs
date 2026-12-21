# Small head box cases of the AG(2,5) area-54 cover piece (key 6272 B case, head box with at most 3 columns)

Setting: the 25 x 30 point/line non-incidence table (ag25.py, `M`), fixed boxes A (lines 2,4,7,8,12,19,23,24,28; 6 x 9) and
B (lines 0,3,4,7,8,11,14,17,18,20,21,22,25,28,29; points 7,11,12) leave 501 cells. The statement's list T holds 12 closed boxes
sorted by column-mask key; in this piece the first one X has <= 3 columns, so X is 2-3 lines (area 30, 32, 36 or 39; 4495
choices) and the other 11 have area >= 54 - (x - 26).

Files (python3 with numpy; cadical on PATH; ag25.py builds its block list on first use, cached in data/):
- `slackX.py`: for every X, exact minimum number of 6x9 boxes through each point / line covering what A, B, X leave (union
  closure). Output `key area colslack rowslack` (row slack = 66 - sum of point minima: 0 for 4483 X, 1 for 12).
- `caseX.py KEY`: the per-point / per-line upper bounds (minimum + slack) for one X.
- `enc.py`: CNF 'choose <= K boxes from a pool covering every zero cell with the fixed boxes, degrees >= 3', plus --key-min
  (statement key order), --row-max / --col-max (incidence budgets), --shapes RxC:n (non-6x9 shapes, at most n each),
  --deficit-max, --q-min / --rows-h3 / --exists-h4 (other hypotheses, optional).
- `run_x.sh KEY`: all-6x9 case for one X (row slack 1: one cube per point). Prints `RESULT ... UNSAT|SAT|UNKNOWN`.
- `patcount.py slackX.py`: mixed cases, counting only: for each X and each multiset P of non-6x9 shapes with area deficit
  <= x - 26, multiplicity-aware row/column incidence slack (each non-6x9 box only lowers the minima of its own rows/columns).
- `xp.py slackX.py KEY PAT` + `run_xp.sh 'KEY PAT'`: per (X, P) CNF with those budgets (PAT like `3x14` or `5x10+6x8`).
Commands: `python3 slackX.py > slackX.txt`; `CAP=120 ./run_x.sh KEY`; `python3 patcount.py slackX.py > patcount.txt`;
`CAP=120 ./run_xp.sh "KEY PAT"`. No Lean header: these are finite SAT / counting checks (Lean would need LRAT per case).
- `ycount.py slackX.py AREA R C`: mixed case with ONE non-6x9 box Y of shape R x C placed explicitly: points of Y need
  >= 1 + ceil(|left| / 9), other points their exact 6x9 minimum (with X); lines alike (/6); counts the (X, Y) pairs that
  survive (area 30 head + 5x10: 0 of 700,340).
- `ycount_list.py` (= ycount.py, prints `SURV xkey yrows ycols` per surviving pair) + `yexact.py slackX.py SURVFILE`: exact
  6x9 point/line minima with X and Y both fixed (10 ovals: 60 point / 90 line incidences) for each surviving pair;
  `ypair.py slackX.py XKEY YROWS YCOLS` prints the caps for a per-pair cover CNF (enc.py --K 10 --fixed A;B;X;Y).
