#!/bin/bash
# ascending refutations with syn12c. usage: ladder.sh tlim nots:size ...   (stops a ladder entry at first SAT)
t=$1; shift; T=6878070434
for job in "$@"; do
  nots=${job%%:*}; s=${job##*:}; tag=$([ $nots = 1 ] && echo lo || echo lm)
  python3 syn12c.py $T $s $nots $tag$s.cnf >/dev/null; python3 cube12b.py $tag$s.cnf c$tag$s >/dev/null; rm -f c$tag$s.SAT
  start=$(date +%s); r=$(bash runcubes.sh c$tag$s $t)
  echo "$(date -u +%T) nots=$nots size=$s: $r ($(( $(date +%s)-start ))s)"
  cp c$tag$s.log logs/; [ -e c$tag$s.SAT ] && { for o in c$tag$s/*.out; do python3 dec12b.py $tag$s.cnf $o; done; }; rm -rf c$tag$s
done
