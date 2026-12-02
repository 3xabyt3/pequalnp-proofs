#!/bin/bash
# one-NOT sizes ascending; stop at the first size with a SAT cube. usage: seq.sh tlim sizes...
t=$1; shift
for s in "$@"; do
  python3 cube12.py o$s.cnf co$s >/dev/null; rm -f co$s.SAT
  bash runcubes.sh co$s $t > co$s.sum
  echo "size $s: $(tr '\n' ' ' < co$s.sum)"
  [ -e co$s.SAT ] && { for o in co$s/*.out; do python3 dec12.py o$s.cnf $o; done; exit 0; }
done
