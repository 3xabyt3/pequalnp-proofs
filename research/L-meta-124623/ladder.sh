#!/bin/bash
# usage: ladder.sh MAXNOT SECS G_start G_end ; 11 annealing workers per size, first success wins, sizes downward
cd $(dirname $0); T=1215018550; MN=$1; SECS=$2
for G in $(seq $3 -1 $4); do
  rm -f out_${MN}_${G}_*; pids=()
  for s in $(seq 1 11); do ./sa 6 6 $T $G $MN $SECS $((G*100+s)) > out_${MN}_${G}_$s.txt & pids+=($!); done
  found=""
  while :; do
    f=$(grep -l '^[0-9]*:' out_${MN}_${G}_*.txt 2>/dev/null | head -1); [ -n "$f" ] && { found=$f; break; }
    alive=0; for p in "${pids[@]}"; do kill -0 $p 2>/dev/null && alive=1; done; [ $alive = 0 ] && break; sleep 1
  done
  for p in "${pids[@]}"; do kill $p 2>/dev/null; done; wait 2>/dev/null
  if [ -n "$found" ]; then echo "$(date -u +%T) maxnot=$MN G=$G FOUND $found"; tail -1 $found; else echo "$(date -u +%T) maxnot=$MN G=$G none in ${SECS}s"; break; fi
done
