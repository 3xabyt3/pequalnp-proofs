#!/bin/bash
# e474c985c0dd all-6x9 subcase: head box X = closed box with column-mask KEY (2-3 columns), 11 ovals with key > KEY cover the
# zero cells left by A, B, X, degrees >= 3, per-row / per-column oval counts within the exact incidence budgets (caseX.py).
# Row slack 1: one cube per row (that row +1, all others exact). Prints RESULT KEY cols cs rs UNSAT|SAT|UNKNOWN [n/N cubes].
# usage: run_x.sh KEY   (env CAP = cadical seconds per CNF, default 120)
D="$(cd "$(dirname "$0")" && pwd)"; key=$1; W=$(mktemp -d); trap 'rm -rf $W' EXIT
A=2,4,7,8,12,19,23,24,28; B=0,3,4,7,8,11,14,17,18,20,21,22,25,28,29
read cols cs rs rmax cmax < <(python3 -I $D/caseX.py $key)
if [ "$rs" -lt 0 ] || [ "$cs" -lt 0 ]; then echo "RESULT $key $cols $cs $rs UNSAT counting"; exit 0; fi
specs=()
if [ "$rs" -eq 0 ]; then specs=("$rmax")
else  # rmax has every row at m+rs; build cubes: row t at m+rs, others at m
  for t in $(seq 0 24); do
    specs+=("$(echo "$rmax" | tr ';' '\n' | awk -F: -v t=$t -v s=$rs '{m=$2-s; if($1==t) m=$2; printf "%s%d:%d", (NR>1?";":""), $1, m}')")
  done
fi
u=0; n=${#specs[@]}; st=UNSAT
for sp in "${specs[@]}"; do
  python3 -I $D/enc.py $W/f.cnf --pool ovals --fixed "$A;$B;$cols" --K 11 --deg 3 --key-min $key --row-max "$sp" --col-max "$cmax" > /dev/null
  r=$(cadical -q -t ${CAP:-120} $W/f.cnf | grep '^s ')
  case "$r" in *UNSAT*) u=$((u+1));; *SATISF*) st=SAT;; *) [ $st = UNSAT ] && st=UNKNOWN;; esac
done
echo "RESULT $key $cols $cs $rs $st $u/$n"
