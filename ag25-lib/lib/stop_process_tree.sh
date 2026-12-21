#!/bin/bash
# tool: kill each captured pid AND all its descendants (e.g. shard loop -> driver -> timeout -> python), so no orphaned grandchildren keep running after a shard stop
# in: PID... (pids you captured with $! or a pid file; never a pgrep -f pattern)   out: nothing; processes gone (SIGTERM, deepest first)
# by: w6 2026-12-20 (work/scratch/w6/se2d2/stoptree.sh; orphaned timeout/python grandchildren made duplicate LP runs)
desc(){ local c; for c in $(pgrep -P "$1"); do desc "$c"; echo "$c"; done; }
for p in "$@"; do kill $(desc "$p") "$p" 2>/dev/null; done
