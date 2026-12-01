#!/bin/bash
# usage: runcubes.sh dir tlim ; stops all on first SAT
d=$1; t=$2; log=$d.log; : > $log
ls $d/*.cnf | xargs -P 11 -I{} bash -c '
  [ -e '"$d"'.SAT ] && exit 0
  out=$(cadical -q -t '"$t"' {} 2>&1); st=$(echo "$out" | grep "^s " | head -1)
  echo "$(date -u +%T) {} ${st:-s UNKNOWN}" >> '"$log"'
  if [ "$st" = "s SATISFIABLE" ]; then echo "$out" > {}.out; touch '"$d"'.SAT; pkill -x cadical; fi'
echo done; grep -c UNSAT $log; grep -c UNKNOWN $log; grep -c " s SATISFIABLE" $log
