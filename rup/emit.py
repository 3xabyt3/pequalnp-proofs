"""emit.py CNF LRAT OUT.lean [--trim-cnf] [--renumber] [--piece 80000] [--piece-steps 1000]
                               [--glue-def FILE --glue-term TERM] [--stats-only | --data-only]

DIMACS CNF + LRAT proof (CaDiCaL `--lrat=true`, RUP steps only; RAT steps are refused) -> one
self-contained Lean file: RupLib.lean (checker + soundness proof) inlined, then
  noncomputable def T : Tr := …      -- all clauses (CNF, then lemmas) + packed hints, Braun tree
  theorem p<q> : go T … = true := by decide +kernel     -- pieces (bounded kernel cache / depth)
  theorem g<q>, fin, chk                                -- glued with go_join / check_of
  theorem unsat : ¬ ∃ τ, ∀ i < k0, SatC τ (cl T B F i)   -- the CNF stored in the tree is UNSAT
  [--glue-*] theorem unsat_gen : ¬ ∃ τ, ∀ i < k0, SatC τ ((TERM).getD i ([], []))  (kernel `agree`)
Lemmas not reachable from the empty clause are dropped (backward reachability over the hints);
--trim-cnf keeps only the CNF clauses the proof uses (statement = that sub-CNF); --renumber renames
variables 1..V by use (narrow masks: 11.2 -> 7.9 GB on a47_20).  The proof is re-run first by a
Python mirror of the Lean checker, so a file is written only when the kernel check should pass.
Prints one TSV line: name, vars, cnf clauses kept/total, lemmas(raw), steps(trimmed), hints,
hint literals, bytes.
"""
import sys, os, argparse

HERE = os.path.dirname(os.path.abspath(__file__))


def read_cnf(path):
    cls, cur, nv = [], [], 0
    with open(path) as f:
        for line in f:
            if line.startswith(("c", "p", "%")):
                if line.startswith("p"):
                    nv = int(line.split()[2])
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    cls.append(cur); cur = []
                else:
                    cur.append(x)
    if cur:
        cls.append(cur)
    return nv, cls


def read_lrat(path, k0):
    """returns dict id -> (lits, hints) for addition lines, in file order (ids increasing)"""
    adds = {}
    order = []
    with open(path) as f:
        for line in f:
            t = line.split()
            if not t or t[0] == "c":
                continue
            if t[1] == "d":
                continue
            cid = int(t[0])
            xs = list(map(int, t[1:]))
            z = xs.index(0)
            lits, hints = xs[:z], xs[z + 1:]
            assert hints[-1] == 0, line
            hints = hints[:-1]
            if any(h < 0 for h in hints):
                sys.exit(f"RAT step at id {cid}: not supported (RUP only)")
            assert cid > k0
            adds[cid] = (lits, hints)
            order.append(cid)
    return adds, order


def code(x):
    return 2 * x if x > 0 else 2 * (-x) + 1


def masks(c):
    p = n = 0
    for l in c:
        if l % 2 == 0:
            p |= 1 << (l // 2)
        else:
            n |= 1 << (l // 2)
    return p, n


def single(x):
    return x & max(x - 1, 0) == 0   # Nat.beq (x &&& (x - 1)) 0 (only called with x != 0)


def rup_ok(allc, i, c, hs):
    """exact mirror of Rup.rup / prop / stepB / unitB"""
    pc, nc = masks(c)
    tA, fA = nc, pc
    for h in hs:
        if not h < i:
            return False
        p, n = masks(allc[h])
        rp = p ^ (p & fA)
        rn = n ^ (n & tA)
        if rn == 0:
            if rp == 0:
                return True
            if not single(rp):
                return False
            tA |= rp
        else:
            if rp != 0 or not single(rn):
                return False
            fA |= rn
    return False


def pack(digits, w):
    x = 0
    for d in reversed(digits):
        x = (x << w) | d
    return x


def build_tree(idxs, cv, hv, lit):
    """Braun layout: local j=0 root, odd j -> left (j//2), even j>0 -> right (j//2 - 1)"""
    if not idxs:
        return "Tr.lf"
    return "(Tr.nd %s %s %s %s %s)" % (build_tree(idxs[1::2], cv, hv, lit), lit(cv[idxs[0]][0]),
                                        lit(cv[idxs[0]][1]), lit(hv[idxs[0]]), build_tree(idxs[2::2], cv, hv, lit))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cnf"); ap.add_argument("lrat"); ap.add_argument("out")
    ap.add_argument("--name", default=None)
    ap.add_argument("--no-trim", action="store_true")
    ap.add_argument("--stats-only", action="store_true")
    ap.add_argument("--piece", type=int, default=80000, help="max hint literals per kernel declaration")
    ap.add_argument("--trim-cnf", action="store_true", help="keep only the CNF clauses the proof uses")
    ap.add_argument("--data-only", action="store_true", help="omit the kernel checks (to time elaboration)")
    ap.add_argument("--renumber", action="store_true", help="rename variables 1..V by use (narrower masks)")
    ap.add_argument("--async-off", action="store_true", help="set_option Elab.async false (experiment: 6 %% less CPU, same RAM)")
    ap.add_argument("--glue-def", help="Lean file defining the CNF as a List (List Nat × List Nat) (pos vars, neg vars) generator")
    ap.add_argument("--glue-term", help="Lean term of that CNF, e.g. \"phpCnf 8 7\"")
    ap.add_argument("--piece-steps", type=int, default=1000, help="max RUP steps per kernel declaration (kernel recursion depth)")
    ap.add_argument("--natlit", action="store_true", help="write data numerals as nat_lit (experiment; no gain measured)")
    a = ap.parse_args()
    nv, cls = read_cnf(a.cnf)
    k0 = len(cls)
    adds, order = read_lrat(a.lrat, k0)
    empties = [cid for cid in order if not adds[cid][0]]
    if not empties:
        sys.exit("no empty clause in the LRAT proof")
    root = empties[0]
    if a.no_trim:
        keep = set(order[:order.index(root) + 1])
    else:
        keep, stack = set(), [root]
        while stack:
            x = stack.pop()
            if x in keep or x <= k0:
                continue
            keep.add(x)
            stack.extend(adds[x][1])
    lem = [cid for cid in order if cid in keep]
    k0full = k0
    if a.trim_cnf:   # keep only the CNF clauses some kept lemma uses (UNSAT of a sub-CNF)
        used = sorted({h for cid in lem for h in adds[cid][1] if h <= k0})
        cls = [cls[h - 1] for h in used]
        newidx = {h: j for j, h in enumerate(used)}
        k0 = len(cls)
    else:
        newidx = {i + 1: i for i in range(k0)}
    for j, cid in enumerate(lem):
        newidx[cid] = k0 + j
    if a.renumber:   # variables renamed 1..V by decreasing use in the kept proof (narrow masks)
        from collections import Counter
        cnt = Counter()
        for cid in lem:
            for h in adds[cid][1]:
                for x in (cls[newidx[h]] if h in newidx and newidx[h] < k0 else adds[h][0]):
                    cnt[abs(x)] += 1
        for c in cls:
            for x in c:
                cnt[abs(x)] += 0
        ren = {v: j + 1 for j, (v, _) in enumerate(sorted(cnt.items(), key=lambda t: (-t[1], t[0])))}
        rn = lambda x: ren[x] if x > 0 else -ren[-x]
        cls = [[rn(x) for x in c] for c in cls]
        adds = {cid: ([rn(x) for x in l], hs) for cid, (l, hs) in adds.items() if cid in keep}
        nv = len(ren)
    allc = [sorted(set(code(x) for x in c)) for c in cls]   # literal codes 2v / 2v+1 (mirror only)
    steps = []
    for cid in lem:
        lits, hints = adds[cid]
        allc.append(sorted(set(code(x) for x in lits)))
        steps.append([newidx[h] for h in hints])
    # python mirror run
    for j, hs in enumerate(steps):
        i = k0 + j
        if not rup_ok(allc, i, allc[i], hs):
            sys.exit(f"mirror check fails at step {j} (lrat id {lem[j]})")
    e = k0 + len(steps) - 1
    assert allc[e] == []
    nhints = sum(len(h) for h in steps)
    hlits = sum(len(allc[h]) for hs in steps for h in hs)
    name = a.name or os.path.splitext(os.path.basename(a.out))[0]
    if a.stats_only:
        print(f"{name}\t{nv}\t{k0}/{k0full}\t{len(order)}\t{len(steps)}\t{nhints}\t{hlits}\t-")
        return
    sys.setrecursionlimit(100000)
    m = len(allc)
    pv = [[l // 2 for l in c if l % 2 == 0] for c in allc]   # positive variables
    nvs = [[l // 2 for l in c if l % 2 == 1] for c in allc]  # negative variables
    w = max(max((l // 2 for c in allc for l in c), default=1).bit_length(), 1)
    F = max(max(len(x) for x in pv), max(len(x) for x in nvs), 1)
    w2 = max(m.bit_length(), 1)
    Fh = max(len(h) for h in steps)
    cv = [(pack(p, w), pack(q, w)) for p, q in zip(pv, nvs)]
    hv = [0] * k0 + [pack([h + 1 for h in hs], w2) for hs in steps]
    lit = (lambda x: f"(nat_lit {x})") if a.natlit else str
    lib = open(os.path.join(HERE, "RupLib.lean")).read()
    n = len(steps)
    args = f"{1 << w} {F} {1 << w2} {Fh} {k0} {n} {e}"
    with open(a.out, "w") as f:
        f.write("import Mathlib\n\n")
        f.write(lib)
        if a.async_off:
            f.write("\nset_option Elab.async false\n")
        f.write(f"\n/-! ## instance {name}: {nv} vars, {k0} clauses, {n} RUP steps, "
                f"{nhints} hints, {hlits} hint literals -/\n\nnamespace Rup\n\n")
        f.write("set_option maxHeartbeats 100000000 in\nnoncomputable def T : Tr :=\n  " + build_tree(list(range(m)), cv, hv, lit) + "\n\n")
        # pieces of at most --piece hint literals each (separate declarations: bounded kernel cache)
        pieces, cur, wt = [], [], 0
        for j, hs in enumerate(steps):
            wj = sum(len(allc[h]) for h in hs)
            if cur and (wt + wj > a.piece or len(cur) >= a.piece_steps):
                pieces.append(cur); cur, wt = [], 0
            cur.append(j); wt += wj
        pieces.append(cur)
        G = f"{1 << w} {F} {1 << w2} {Fh}"
        if a.data_only:
            f.write("end Rup\n"); f.close(); print(f"{name}\tdata-only"); return
        for q, pc in enumerate(pieces):
            f.write(f"theorem p{q} : go T {G} {len(pc)} {k0 + pc[0]} = true := by decide +kernel\n\n")
        # g_q : go T (steps from piece q to the end) (start of piece q) = true
        last = len(pieces) - 1
        f.write(f"theorem g{last} : go T {G} {len(pieces[last])} {k0 + pieces[last][0]} = true := p{last}\n\n")
        for q in range(last - 1, -1, -1):
            b = len(pieces[q]); rest = n - pieces[q + 1][0]; i0 = k0 + pieces[q][0]
            f.write(f"theorem g{q} : go T {G} {rest + b} {i0} = true :=\n"
                    f"  go_join T {G} {b} {rest} {rest + b} {i0} {i0 + b} rfl rfl p{q} g{q + 1}\n\n")
        f.write(f"theorem fin : and (Nat.blt {e} (Nat.add {k0} {n})) (and (Nat.beq (get T {e}).1 (nat_lit 0)) "
                f"(Nat.beq (get T {e}).2.1 (nat_lit 0))) = true := by\n  decide +kernel\n\n")
        f.write(f"theorem chk : check T {args} = true := check_of T {args} g0 fin\n\n")
        if a.glue_def:
            f.write(open(a.glue_def).read() + "\n")
            fx = f"(fun i => ({a.glue_term}).getD i ([], []))"
            f.write(f"theorem agr : agree T {1 << w} {F} {fx} {k0} = true := by decide +kernel\n\n")
            f.write(f"/-- the user-facing statement: no assignment satisfies `{a.glue_term}` -/\n"
                    f"theorem unsat_gen : ¬ ∃ τ : Nat → Bool, ∀ i < {k0}, SatC τ (({a.glue_term}).getD i ([], [])) :=\n"
                    f"  unsat_of_check_gen T {args} {fx} (by simp only [agr, chk, Bool.and_self])\n\n#print axioms unsat_gen\n\n")
        f.write(f"theorem unsat : ¬ ∃ τ : Nat → Bool, ∀ i < {k0}, SatC τ (cl T {1 << w} {F} i) :=\n"
                f"  unsat_of_check T {args} chk\n\n#print axioms unsat\n\nend Rup\n")
    sz = os.path.getsize(a.out)
    print(f"{name}\t{nv}\t{k0}/{k0full}\t{len(order)}\t{len(steps)}\t{nhints}\t{hlits}\t{sz}")


if __name__ == "__main__":
    main()
