#!/bin/bash
cd "$(dirname "$0")/.."
for x in b9e21 bf834; do
  python3 -I covlist_gen.py test/$x/Main.lean auto test/$x/proof.lean > test/$x/gen.log 2>&1 || { echo gen fail $x; continue; }
  /usr/bin/time -v lib/lean_compile.sh $PWD/test/$x/proof.lean > test/$x/proof.log 2>&1
  echo "$x: $(grep -cE ': error' test/$x/proof.log) errors, $(grep -c 'sorry' test/$x/proof.log) sorry, $(grep -E 'Elapsed|Maximum res|Exit status' test/$x/proof.log | tr '\n' ' ')"
done
