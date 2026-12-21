#!/bin/bash
# lean_check.sh FILE.lean [LOG]: compile one Lean file inside a Lake project that has Mathlib, quietly.
# The compiler output goes to LOG (default: FILE without .lean + .compile.log); ONE line is printed:
#   PASS|FAIL|SORRY wall=<s> axioms=[...] errors=<n>
# Exit code = the compiler's. LEAN_PROJECT = the Lake project directory (default: the current directory).
# Optional LEAN_TIMEOUT (seconds, default 1800).
f=$(readlink -f "$1"); [ -f "$f" ] || { echo "usage: lean_check.sh FILE.lean [LOG]"; exit 2; }
log=${2:-${f%.lean}.compile.log}
t0=$(date +%s)
( cd "${LEAN_PROJECT:-.}" && timeout "${LEAN_TIMEOUT:-1800}" lake env lean "$f" ) > "$log" 2>&1; rc=$?
wall=$(( $(date +%s) - t0 ))
ax=$(grep -o "depends on axioms: \[[^]]*\]" "$log" | tail -1 | sed 's/depends on axioms: //')
ne=$(grep -c ': error' "$log")
if [ $rc -ne 0 ] || [ "$ne" -gt 0 ]; then v=FAIL; elif grep -q "declaration uses 'sorry'" "$log"; then v=SORRY; else v=PASS; fi
echo "$v wall=${wall}s axioms=${ax:-?} errors=$ne $(grep -m1 ': error' "$log" | cut -c1-160)"
exit $rc
