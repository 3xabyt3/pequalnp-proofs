#!/bin/bash
# lean_compile.sh FILE.lean: compile one Lean file inside a Lake project that has Mathlib; the compiler output goes to
# stdout/stderr, the exit code is the compiler's. LEAN_PROJECT = the Lake project directory (default: the current
# directory). Optional LEAN_TIMEOUT (seconds, default 1800).
f=$(readlink -f "$1"); [ -f "$f" ] || { echo "usage: lean_compile.sh FILE.lean"; exit 2; }
cd "${LEAN_PROJECT:-.}" && exec timeout "${LEAN_TIMEOUT:-1800}" lake env lean "$f"
