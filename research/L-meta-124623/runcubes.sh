#!/bin/bash
# usage: runcubes.sh dir tlim ; 11 parallel cadical, stops all on first SAT
d=$1; t=$2; log=$d.log; : > $log
ls $d/*.cnf | xargs -P 11 -I{} bash -c '
  [ -e '"$d"'.SAT ] && exit 0
  out=$(cadical $CADOPTS -q -t '"$t"' {} 2>&1); st=$(echo "$out" | grep "^s " | head -1)
  echo "$(date -u +%T) {} ${st:-s UNKNOWN}" >> '"$log"'
  if [ "$st" = "s SATISFIABLE" ]; then echo "$out" > {}.out; touch '"$d"'.SAT; pkill -x cadical; fi'
echo "done unsat=$(grep -c UNSAT $log) unknown=$(grep -c UNKNOWN $log) sat=$(grep -c ' s SATISFIABLE' $log)"
