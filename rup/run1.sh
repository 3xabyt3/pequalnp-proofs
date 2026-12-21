#!/bin/bash
# run1.sh FILE.lean: compile via lib/lean_compile.sh on <= 2 cores; prints wall/user/maxrss (time) and lean output tail
f=$(readlink -f "$1")
/usr/bin/time -f "TIME wall %e s user %U s maxrss %M KB exit %x" taskset -c ${CORES:-10,11} $(dirname "$0")/lib/lean_compile.sh "$f" 2>&1 | tail -${2:-8}
