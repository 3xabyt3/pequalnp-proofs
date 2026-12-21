#!/bin/bash
# tool: slot scheduler: watch a set of running pids; whenever one exits start the next job from a list in its place (the new job then holds the slot) (nice + timeout + ulimit -v), until all jobs are started
# in: start_jobs_on_free_slots.sh -p "pid pid ..." | -P pidfile... -f jobs.txt [-t SEC=5400] [-m KB=4000000] [-z NICE=10] [-c CWD=.] [-o LOGDIR=.] [-i POLL=10] -- cmd    (job line is appended as args; cmd e.g. python3 -I)   out: LOGDIR/j<n>.log, LOGDIR/j<n>.pid, one 'slot idx -> job n' line per start
# by: linux-harvest-D 2026-12-20 (from work/scratch/w5/p1a5e/slots.sh, slots2.sh)
PIDS=(); FILE=""; TO=5400; MEM=4000000; NI=10; CWD=.; OUT=.; POLL=10
usage() { sed -n 2,4p "$0" | sed 's/^# //'; exit "${1:-0}"; }
while [ $# -gt 0 ]; do case "$1" in
  -p) PIDS+=($2); shift 2;; -P) PIDS+=($(cat "$2")); shift 2;; -f) FILE=$2; shift 2;; -t) TO=$2; shift 2;; -m) MEM=$2; shift 2;;
  -z) NI=$2; shift 2;; -c) CWD=$2; shift 2;; -o) OUT=$2; shift 2;; -i) POLL=$2; shift 2;; -h|--help) usage 0;; --) shift; break;;
  *) echo "unknown $1" >&2; usage 2;; esac; done
[ -z "$FILE" ] || [ ${#PIDS[@]} -eq 0 ] && usage 2
mapfile -t jobs < <(grep -v '^\s*\(#\|$\)' "$FILE")
OUT=$(readlink -f "$OUT"); mkdir -p "$OUT"; cd "$CWD" || exit 2
CMD=("$@")
pids=("${PIDS[@]}"); n=0; total=${#jobs[@]}
while [ $n -lt $total ]; do
  for idx in "${!pids[@]}"; do
    p=${pids[$idx]}; [ -z "$p" ] && continue
    if ! kill -0 $p 2>/dev/null; then
      j=${jobs[$n]}; log="$OUT/j$n.log"
      (ulimit -v $MEM; exec nice -n $NI timeout $TO "${CMD[@]}" $j > $log 2>&1) &
      pids[$idx]=$!; echo $! > "$OUT/j$n.pid"; echo "$(date -u +%H:%M:%S) slot $idx -> job $n: ${CMD[*]} $j pid $!"
      n=$((n+1)); [ $n -ge $total ] && break
    fi
  done
  [ $n -lt $total ] && sleep $POLL
done
echo "all $total jobs started"
