#!/bin/bash
# validate.sh LISTFILE OUTDIR SECS : run `find --cores 3` on each SRC in LISTFILE (one per line: label SRC), sequentially
# (one search at a time), and append "label status time box" rows to OUTDIR/table.tsv
L=$1; O=$2; T=${3:-300}
mkdir -p "$O"
while read -r lab src; do
  [ -z "$lab" ] && continue
  log="$O/$lab.log"
  ( ulimit -v 30000000; nice -n 5 timeout $((T+300)) python3 -I screenwit.py find "$src" --cores "${CORES:-3}" --timeout "$T" --W "${WB:-8}" --out "$O/$lab" ) > "$log" 2>&1
  res=$(grep -m1 '^RESULT' "$log" || echo "RESULT ERROR $(grep -m1 -E 'Unsupported|Error' "$log")")
  box=$(grep -m1 '^# box' "$log" | cut -c8-)
  echo -e "$lab\t$res\t$box" >> "$O/table.tsv"
done < "$L"
