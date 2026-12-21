#!/bin/bash
# e474c985c0dd mixed subcase: head X (KEY) + 11 boxes = 6x9 ovals + the non-6x9 shapes of PAT ('RxC+RxC', at most that many),
# key > KEY, cover, degrees >= 3, row count <= m_i(X) + row slack, column <= m_j(X) + col slack (xp.py, multiplicity-aware).
# usage: run_xp.sh 'KEY PAT' (one census option) ; env CAP (default 120). Prints RESULT KEY PAT cols rs cs UNSAT|SAT|UNKNOWN
D="$(cd "$(dirname "$0")" && pwd)"; set -- $1; key=$1; pat=$2; W=$(mktemp -d); trap 'rm -rf $W' EXIT
A=2,4,7,8,12,19,23,24,28; B=0,3,4,7,8,11,14,17,18,20,21,22,25,28,29
read cols rs cs rmax cmax shp < <(python3 -I $D/xp.py $D/slackX.py $key $pat)
if [ "$rs" -lt 0 ] || [ "$cs" -lt 0 ]; then echo "RESULT $key $pat $cols $rs $cs UNSAT counting"; exit 0; fi
python3 -I $D/enc.py $W/f.cnf --fixed "$A;$B;$cols" --K 11 --deg 3 --key-min $key --shapes "$shp" --row-max "$rmax" --col-max "$cmax" > $W/enc.txt
r=$(cadical -q -t ${CAP:-120} $W/f.cnf | grep '^s ')
case "$r" in *UNSAT*) st=UNSAT;; *SATISF*) st=SAT;; *) st=UNKNOWN;; esac
echo "RESULT $key $pat $cols $rs $cs $st $(cat $W/enc.txt | awk '{print "pool="$2}')"
