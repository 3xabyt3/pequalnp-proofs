#!/bin/bash
# tool: compile a Lean file with lean_compile.sh and poll the lean process memory (VmRSS VmHWM kB) every 3 s; writes TAG.log (compiler output), TAG.time (/usr/bin/time -v), TAG.mem (secs rss hwm lines, last line 'exit RC wall S')
# in: FILE TAG [OUTDIR=.]   env LEANC=<compile script, default lean_compile.sh next to this script>   out: OUTDIR/TAG.log TAG.mem TAG.time
# by: linux-harvest-D 2026-12-20 (from work/scratch/w2/lite/run.sh)
case "$1" in -h|--help|"") sed -n 2,4p "$0"; exit 0;; esac
F=$(readlink -f "$1"); T=$2; D=${3:-.}; LEANC=${LEANC:-$(dirname "$0")/lean_compile.sh}
mkdir -p "$D"
s=$(date +%s)
/usr/bin/time -v "$LEANC" "$F" > $D/$T.log 2> $D/$T.time &
P=$!
: > $D/$T.mem
while kill -0 $P 2>/dev/null; do
  for q in $(pgrep -x lean); do
    if grep -q "$F" /proc/$q/cmdline 2>/dev/null; then
      echo "$(( $(date +%s)-s )) $(awk '/VmRSS|VmHWM/{printf "%s ",$2}' /proc/$q/status)" >> $D/$T.mem
    fi
  done
  sleep 3
done
wait $P; echo "exit $? wall $(( $(date +%s)-s ))" >> $D/$T.mem
