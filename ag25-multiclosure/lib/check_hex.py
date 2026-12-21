#!/usr/bin/env python3
"""check_hex.py FILE [LIMIT=16]: fail (exit 1) if any run of [0-9a-fA-F] is longer than LIMIT.
Runs inside the verbatim hub statement (from `theorem OG.` to the next `:= by`, name included)
are reported but exempt."""
import re, sys
s = open(sys.argv[1]).read(); lim = int(sys.argv[2]) if len(sys.argv) > 2 else 16
bad = []; exempt = []; longest = 0
spans = []
for st in re.finditer(r'theorem OG\.', s):
    en = s.find(':= by', st.start())
    spans.append((st.start(), en if en >= 0 else len(s)))
for mt in re.finditer(r'[0-9a-fA-F]+', s):
    n = len(mt.group())
    if any(a <= mt.start() < b for a, b in spans):
        if n > lim:
            exempt.append(mt.group())
        continue
    longest = max(longest, n)
    if n > lim:
        line = s.count('\n', 0, mt.start()) + 1
        bad.append((line, mt.group()[:40]))
print(f'{sys.argv[1]}: longest hex run {longest} (limit {lim}); exempt runs >{lim} inside the verbatim statement: {[len(x) for x in exempt]}')
for l, g in bad[:10]:
    print(f'  line {l}: {g}...')
sys.exit(1 if bad else 0)
