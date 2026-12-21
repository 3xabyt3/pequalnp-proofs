"""mktable.py VALDIR : markdown table from validate.sh output (label, status, seconds, iters, clauses, box)"""
import sys, re, os
d = sys.argv[1]
print('| unit | result | s | iters | vars/clauses (last) | note |')
print('|---|---|---|---|---|---|')
for ln in open(os.path.join(d, 'table.tsv')):
    lab, res, box = (ln.rstrip('\n').split('\t') + ['', ''])[:3]
    m = re.match(r'RESULT (\w+) time=([\d.]+)s stats=(.*)', res)
    if not m:
        print(f'| {lab} | {res[:60]} | | | | |'); continue
    st, t, stats = m.group(1), float(m.group(2)), m.group(3)
    it = re.search(r"'iters': (\d+)", stats); v = re.search(r"'vars': (\d+)", stats); c = re.search(r"'clauses': (\d+)", stats)
    lv = re.search(r"'last_viol': (\d+)", stats)
    note = f'last relaxed model: {lv.group(1)} exact violations' if lv else ''
    sm = re.search(r"'structural': \[\('([^']*)', (\d)", stats)
    if sm: note = f'structural: clean word {sm.group(1)} colour {sm.group(2)} has score ≡ 0'
    log = open(os.path.join(d, lab + '.log')).read()
    if 'all-lengths' in log: note += ' ' + re.search(r'all-lengths rejection per colour: (.*)', log).group(1)
    print(f"| {lab} | {st} | {t:.0f} | {it.group(1) if it else ''} | {v.group(1) if v else ''}/{c.group(1) if c else ''} | {note} |")
