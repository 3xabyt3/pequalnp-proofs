#!/bin/bash
cd "$(dirname "$0")/.."
for c in 7:x_4_12_28 4:x_7_12_28; do
  x=${c%%:*}; f=${c##*:}
  python3 -I covlist_gen.py test/child$x/Main.lean certs/$f.npy test/child$x/proof.lean > test/child$x/gen.log 2>&1 || { echo gen fail $x; continue; }
  /usr/bin/time -v lib/lean_compile.sh $PWD/test/child$x/proof.lean > test/child$x/proof.log 2>&1
  echo "child $x: $(grep -cE ': error' test/child$x/proof.log) errors, $(grep -c 'sorry' test/child$x/proof.log) sorry, $(grep -E 'Elapsed|Maximum res|Exit status' test/child$x/proof.log | tr '\n' ' ')"
done
