#!/bin/bash
cd "$(dirname "$0")/.."
lib/lean_compile.sh $PWD/test/child12/axioms.lean > test/child12/axioms.log 2>&1
echo "axioms: $(grep -A3 'depends on axioms' test/child12/axioms.log | tr '\n' ' ')"
python3 -I covlist_gen.py test/bf834/Main.lean auto test/bf834/proof15.lean --limit 15000 > test/bf834/gen15.log 2>&1 || echo genfail
/usr/bin/time -v lib/lean_compile.sh $PWD/test/bf834/proof15.lean > test/bf834/proof15.log 2>&1
echo "bf834 limit15000: $(grep -cE ': error' test/bf834/proof15.log) errors, $(grep -E 'Elapsed|Maximum res|Exit status' test/bf834/proof15.log | tr '\n' ' ')"
