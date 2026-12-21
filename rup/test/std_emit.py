"""std_emit.py CNF LRAT OUT.lean: same instance for Std.Tactic.BVDecide.LRAT.check via decide +kernel (baseline)."""
import sys
cnf, lrat, out = sys.argv[1:4]
cls, cur = [], []
for line in open(cnf):
    if line[0] in "cp":
        continue
    for t in line.split():
        x = int(t)
        if x == 0: cls.append(cur); cur = []
        else: cur.append(x)
acts = []
for line in open(lrat):
    t = line.split()
    if t[1] == "d":
        acts.append(".del #[%s]" % ",".join(t[2:-1])); continue
    xs = list(map(int, t[1:])); z = xs.index(0); lits, hs = xs[:z], xs[z + 1:-1]
    if lits:
        acts.append(".addRup %s #[%s] #[%s]" % (t[0], ",".join("(%d : Int)" % l for l in lits), ",".join(map(str, hs))))
    else:
        acts.append(".addEmpty %s #[%s]" % (t[0], ",".join(map(str, hs)))); break
lit = lambda x: "(%d, %s)" % (abs(x) - 1, "true" if x > 0 else "false")
with open(out, "w") as f:
    f.write("import Std.Tactic.BVDecide.LRAT.Checker\nopen Std.Sat Std.Tactic.BVDecide.LRAT\n\n")
    f.write("def cnf : CNF Nat := ⟨#[%s]⟩\n\n" % ",\n  ".join("CNF.Clause.ofLiterals [%s]" % ",".join(map(lit, c)) for c in cls))
    f.write("def pf : Array IntAction := #[%s]\n\n" % ",\n  ".join(acts))
    f.write("theorem t : check pf cnf = true := by decide +kernel\n#print axioms t\n")
