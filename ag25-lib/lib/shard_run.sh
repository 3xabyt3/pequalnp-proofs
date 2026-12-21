#!/bin/bash
# tool: run a command over a job list in N shards (job k goes to shard k mod N), each job under nice + timeout + memory cap, one output file per job, done jobs skipped (resumable), pids file for waitpids.sh
# in: shard_run.sh [-n N] [-s S] [-t SEC] [-m KB] [-z NICE] [-d DONE_REGEX] [-o OUTDIR] [-r] (-f jobs.txt | -R A:B[:STEP]) -- cmd args ({} = job line)   out: OUTDIR/<job>.out per job, OUTDIR/shard_<s>.log, OUTDIR/pids; exit 0
# by: linux-harvest 2026-12-20 (from w6/sd1ea/shard.sh, w5/ud17d/shard.sh, w6/s03df/shard.sh)
#
# Jobs: lines of -f FILE (blank lines and #comments skipped) or integers of -R A:B[:STEP] (B exclusive).
# Job k (0-based) belongs to shard k % N.  Without -s: starts N background shards (nohup, setsid) and writes
# their pids to OUTDIR/pids (wait with tools/waitpids.sh $(cat OUTDIR/pids)); with -s S: runs shard S in the
# foreground.  {} in the command is replaced by the job line (every occurrence); a job line with spaces is
# split into words when {} is a whole argument, so 'lp.py {}' with the line '6 1 3' runs 'lp.py 6 1 3'.
# Output: OUTDIR/<tag>.out (tag = job line with spaces -> _, '/' -> -), stdout+stderr of the job.
# Skip rule: the .out exists AND (no -d, or it matches DONE_REGEX, e.g. -d 'MIN FREE|LP ').  -r: rerun all.
# Defaults: N=3 (owner: <= 3 processes while workers run units), timeout 600 s, memory 4000000 KB (ulimit -v),
# nice 15, OUTDIR ./shard_out.  Timeouts leave '# TIMEOUT' as the last line of the .out (exit 124).
# -D: dry run (print shard, job, command; run nothing).
set -u
N=3; S=""; TO=600; MEM=4000000; NI=15; DONE=""; OUT=./shard_out; FILE=""; RANGE=""; RERUN=0; DRY=0
usage() { sed -n '2,21p' "$0" | sed 's/^# \{0,1\}//'; exit "${1:-0}"; }
while [ $# -gt 0 ]; do
  case "$1" in
    -n) N=$2; shift 2;; -s) S=$2; shift 2;; -t) TO=$2; shift 2;; -m) MEM=$2; shift 2;; -z) NI=$2; shift 2;;
    -d) DONE=$2; shift 2;; -o) OUT=$2; shift 2;; -f) FILE=$2; shift 2;; -R) RANGE=$2; shift 2;;
    -r) RERUN=1; shift;; -D) DRY=1; shift;; -h|--help) usage 0;; --) shift; break;;
    *) echo "unknown option $1" >&2; usage 2;;
  esac
done
[ $# -gt 0 ] || { echo "no command after --" >&2; usage 2; }
[ -n "$FILE$RANGE" ] || { echo "need -f jobs.txt or -R A:B" >&2; usage 2; }
jobs() {
  if [ -n "$FILE" ]; then grep -v '^[[:space:]]*\(#\|$\)' "$FILE"
  else IFS=: read -r a b st <<< "$RANGE"; seq "$a" "${st:-1}" $((b - 1)); fi
}
mkdir -p "$OUT"
if [ -z "$S" ] && [ "$DRY" = 0 ]; then
  self=$(readlink -f "$0"); : > "$OUT/pids"
  args=(-n "$N" -t "$TO" -m "$MEM" -z "$NI" -o "$OUT")
  [ -n "$DONE" ] && args+=(-d "$DONE"); [ -n "$FILE" ] && args+=(-f "$FILE"); [ -n "$RANGE" ] && args+=(-R "$RANGE")
  [ "$RERUN" = 1 ] && args+=(-r)
  for ((s = 0; s < N; s++)); do
    setsid nohup bash "$self" "${args[@]}" -s "$s" -- "$@" > "$OUT/shard_$s.log" 2>&1 < /dev/null &
    echo $! >> "$OUT/pids"
  done
  echo "started $N shards, pids $(tr '\n' ' ' < "$OUT/pids")-> $OUT/pids"; exit 0
fi
k=0
while IFS= read -r job; do
  mine=$((k % N)); k=$((k + 1))
  if [ -n "$S" ] && [ "$mine" != "$S" ]; then continue; fi
  tag=$(printf '%s' "$job" | tr ' /' '_-'); f="$OUT/$tag.out"
  cmd=()
  for w in "$@"; do
    if [ "$w" = "{}" ]; then read -r -a parts <<< "$job"; cmd+=("${parts[@]}"); else cmd+=("${w//\{\}/$job}"); fi
  done
  if [ "$DRY" = 1 ]; then echo "shard $mine job $job : ${cmd[*]}"; continue; fi
  if [ "$RERUN" = 0 ] && [ -f "$f" ]; then
    if [ -z "$DONE" ] || grep -Eq "$DONE" "$f"; then continue; fi
  fi
  ( ulimit -v "$MEM"; exec nice -n "$NI" timeout "$TO" "${cmd[@]}" ) > "$f" 2>&1
  rc=$?; [ $rc = 124 ] && echo "# TIMEOUT $TO s" >> "$f"
  echo "$(date -u +%H:%M:%S) job $job rc $rc"
done < <(jobs)
echo "SHARD ${S:-all} DONE"
