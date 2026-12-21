#!/bin/bash
# tool: resumable timed rounds: run a command ROUNDS times, each round under timeout, appending to one .all file; the START argument of each round is 1 + the largest number in the first column of the lines already there
# in: resume_rounds.sh -o FILE.all -n ROUNDS [-t SEC=600] [-m KB=4000000] [-z NICE=10] [-s START0=0] -- cmd args ({START} = next start index; appended as last arg if absent)   out: FILE.all (stdout+stderr of every round appended)
# by: linux-harvest-D 2026-12-20 (from work/scratch/w2/p0e76/chain.sh)
OUT=""; N=1; TO=600; MEM=4000000; NI=10; ST0=0
usage() { sed -n 2,4p "$0" | sed 's/^# //'; exit "${1:-0}"; }
while [ $# -gt 0 ]; do case "$1" in
  -o) OUT=$2; shift 2;; -n) N=$2; shift 2;; -t) TO=$2; shift 2;; -m) MEM=$2; shift 2;; -z) NI=$2; shift 2;; -s) ST0=$2; shift 2;;
  -h|--help) usage 0;; --) shift; break;; *) echo "unknown $1" >&2; usage 2;; esac; done
[ -z "$OUT" ] || [ $# -eq 0 ] && usage 2
for r in $(seq 1 $N); do
  st=$(grep -h '^[0-9]' "$OUT" 2>/dev/null | awk -v z=$ST0 'BEGIN{m=z-1}{if($1>m)m=$1}END{print m+1}')
  args=(); has=0; for a in "$@"; do if [ "$a" = "{START}" ]; then args+=("$st"); has=1; else args+=("$a"); fi; done
  [ $has -eq 0 ] && args+=("$st")
  (ulimit -v $MEM; nice -n $NI timeout $TO "${args[@]}" >> "$OUT" 2>&1)
done
