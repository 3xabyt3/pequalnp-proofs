#!/usr/bin/env python3
"""gen.py MAIN OUT [--work DIR] [--timeout S] [--stats-only]   (python3 -I; tools/cube, 2026-12-17)

Boolean-cube generator for the eight-coordinate `Q := F s + F sᶜ` pieces (family 76397e124c34, FQ template):
statement -> CSP (tools/cube/fq2.py) -> CNF -> CaDiCaL --lrat -> tools/rup/emit.py + CubeLib certificate +
FQGlue statement glue -> one Lean file (kernel only: decide +kernel; axioms propext/Classical.choice/Quot.sound).

Exit codes:
  0  proof file written to OUT (compile it with lean_compile.sh; LEANC_HEAVY when > 200 KB)
  2  not this family / template (or a hypothesis shape the CSP does not model)
  3  SAT on the encoding (mod-3 template; row sums and N = 12 are not encoded): the model is a counterexample
     candidate (refutation route; check it against the full statement by hand)
  4  UNSAT but the proof is too big for one hub file (> 7.5 M hint literals) or the solver budget ran out:
     split by case (a = 0 / 1, F{i} signs, nd-graph type) and rerun on the pieces
  (S6 route, s6.py: bfe91ca205fd / f0a0cc0604c2 = A-structure units -> exit 4 with OUT.split/ = certified
     lesson-15 split; their canonical children (pins as a Finset) -> exit 0 one-file proof)
  5  statement recognised and UNSAT, proof fits, but a hypothesis needed by the encoding has no Lean glue yet
     (H14 `∃ a b` A-structure): finish FQGlue first
  --demo hex|tri OUT : the bfe91ca205fd core with the A-structure replaced by an explicit nd-pattern (hexagon /
     two triangles on {2..7}, a = 1, b = 0) - an end-to-end test of the pipeline on the real hypothesis set.
"""
import json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fq2  # noqa: E402
import pipeline  # noqa: E402

CORE = [
    "F ∅ = 1 → F Finset.univ = -1 →",
    "(∀ s, F s ∣ (2:ℤ)^s.card) →",
    "(∀ i : Fin 8, Q {i} = 0) →",
    "(∀ i : Fin 8, F {i} = 1 ∨ F {i} = -2) →",
    "(∀ i : Fin 8, ∀ t : V, i ∉ t → Q (insert i t) = Q t + ∑ k ∈ t, Q {i,k}) →",
    "(∀ i j : Fin 8, Q {0,1} ≤ Q {i,j}) →",
    "Q {0,1} = -18",
]
H12_3 = "(∀ i j : Fin 8, i ≠ j → ∀ s : V, s.card = 2 → i ∉ s → j ∉ s → (3:ℤ) ∣ D i j s - D i j ∅ - ∑ k ∈ s, (D i j {k} - D i j ∅))"
H13 = "(∀ i j : Fin 8, i ≠ j → (3:ℤ) ∣ (F {i,j}-1) + ∑ k ∈ ({i,j}:V)ᶜ, (F {i,j,k}-1))"
H14_01 = "(a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1))"

DEMO_PINS = {
    'hex': [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (2, 7)],
    'tri': [(2, 3), (3, 4), (2, 4), (5, 6), (6, 7), (5, 7)],
}


def norm(s):
    return re.sub(r'\s+', ' ', s).strip()


def mask_of(txt):
    return sum(1 << int(v) for v in txt.split(','))


def classify(stmt):
    """-> (opts, glue_ok, exact) or None (not the FQ template)"""
    s = norm(stmt)
    if 'let Q := fun s : V => F s + F sᶜ' not in s or not all(norm(c) in s for c in CORE):
        return None
    if 'let J' in s or 'let X' in s:
        return None                      # J-sum pieces: not modelled
    opts = {'unit': [], 'parts': ['core', 'Q3', 'Q4', 'H13', 'H12', 'H14', 'CNT']}
    exact = True
    if norm(H12_3) not in s:
        exact = False                    # mod-9 variants: modelled by their mod-3 card-2 consequence only
    if norm(H13) not in s:
        opts['parts'].remove('H13'); exact = False
    if H14_01 not in s:
        opts['parts'].remove('H14'); opts['parts'].remove('CNT'); exact = False
    # literal hypotheses on F at singletons / pairs, anywhere in the arrow chain
    for neg, body, val in re.findall(r'(¬\s*)?\(?F \{([0-9,]+)\} = (-?\d+)\)?\s*→', s):
        opts['unit'].append([mask_of(body), 'ne' if neg else 'eq', int(val)])
    opts['pins'] = []
    for neg, a_, b_ in re.findall(r'(¬\s*)?\(9:ℤ\) ∣ Q \{(\d),(\d)\} →', s):
        opts['pins'].append([min(int(a_), int(b_)), max(int(a_), int(b_)), bool(neg)])
    if '¬((A 0).card ≤ 3)' in s:
        opts['case'] = 0
    elif '((A 0).card ≤ 3)' in s:
        opts['case'] = 1
    glue_ok = norm(H12_3) in s and norm(H13) in s and H14_01 in s
    return opts, glue_ok, exact


def unit_main(name, stmt, c):
    """Lean proof of a recognised FQ unit (mod-3 template): hypotheses found by `assumption`"""
    cases = []
    for _, kind in c.unit_facts:
        if kind[0] == 'F':
            _, m, k, v = kind
            fs = '{' + ','.join(str(i) for i in range(8) if m >> i & 1) + '}'
            lem = 'uf_F' if k == 'eq' else 'uf_Fne'
            cases.append(f'    · exact {lem} F a0 {m} ({v}) (by norm_num) (by rw [show ofMask {m} = {fs} by decide]; assumption)')
        elif kind[0] == 'Q9':
            _, a_, b_, nd = kind
            cases.append(f'    · exact uf_Q9{"" if nd else "d"} F a0 {a_} {b_} (by decide) (by assumption)')
        elif kind[0] == 'case':
            hc = 'hc1' if kind[1] == 1 else 'hc0'
            cases.append(f'    · unfold FactHolds; simp only [List.map]; rw [evalD_fab, {hc} (by assumption)]; decide')
    n = len(c.unit_facts)
    pat = ' | '.join(['rfl'] * n) if n > 1 else 'rfl'
    hu = ("  have hu : ∀ f ∈ unitFacts, FactHolds (xF F a0) f := by\n"
          "    intro f hf\n"
          "    simp only [unitFacts, List.mem_cons, List.not_mem_nil, or_false] at hf\n"
          + (f"    rcases hf with {pat}\n" + "\n".join(cases) + "\n" if n else "    exact absurd hf (by simp)\n"))
    return (f"open Rup in\ntheorem {name} : {stmt} := by\n"
            "  intro V F\n  intros\n"
            "  obtain ⟨a0, hc1, hc0, h14⟩ := fq_h14 F unitFacts (by assumption)\n"
            + hu +
            "  have H := fq_facts F a0 unitFacts (by assumption) (by assumption) (by assumption) (by assumption)\n"
            "    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)\n"
            "    (by assumption) hu\n"
            "  have hfs : ∀ n, FactHolds (xF F a0) (fqFact unitFacts n) := fun n =>\n"
            "    if h : 9235 ≤ n ∧ n < 9260 then h14 n h.1 h.2 else H n h\n"
            "  exact SS.refute @CHK@ (xF F a0) fqFactU @NF@ (fun i _ => hfs i) hcn hdm hok chk\n\n"
            f"#print axioms {name}\n")


def glue_text(c, masked):
    uf = '[' + ', '.join(t for t, _ in c.unit_facts) + ']'
    g = open(os.path.join(HERE, 'FQGlue.lean')).read()
    return g + (f"\nnamespace Rup\nnoncomputable section\ndef unitFacts : List Fact := {uf}\n"
                f"def fqFactU : Nat → Fact := {'fqFactM' if masked else 'fqFact'} unitFacts\nend\nend Rup\n")


def demo_statement(kind):
    pins = DEMO_PINS[kind]
    lines = []
    for i in range(2, 8):
        lines.append(f"¬ (9:ℤ) ∣ Q {{1,{i}}} →")
        lines.append(f"(9:ℤ) ∣ Q {{0,{i}}} →")
    for i in range(2, 8):
        for j in range(i + 1, 8):
            lines.append(("¬ " if (i, j) in pins else "") + f"(9:ℤ) ∣ Q {{{i},{j}}} →")
    stmt = ("let V := Finset (Fin 8)\n∀ F : V → ℤ, (F {0} = 1) →\nlet Q := fun s : V => F s + F sᶜ\n"
            "let N := (Finset.univ.filter (fun s : V => s.card = 2 ∧ ¬ (9:ℤ) ∣ Q s)).card\n"
            "F ∅ = 1 → F Finset.univ = -1 →\n(∀ s, F s ∣ (2:ℤ)^s.card) →\n(∀ i : Fin 8, Q {i} = 0) →\n"
            "(∀ i : Fin 8, F {i} = 1 ∨ F {i} = -2) →\n(∀ i j : Fin 8, i ≠ j → (F {i,j},Q {i,j}) ∈\n"
            "  ({(-1,-33),(-2,-18),(-4,-6),(2,-6),(-2,0),(1,0),(4,0),\n    (-1,3),(2,3),(1,9),(-4,12),(4,36)} : Finset (ℤ × ℤ))) →\n"
            "(∀ i : Fin 8, (∑ j ∈ Finset.univ.erase i, Q {i,j}) = 0) →\n"
            "(∀ i : Fin 8, ∀ t : V, i ∉ t → Q (insert i t) = Q t + ∑ k ∈ t, Q {i,k}) →\n"
            "(∀ i j : Fin 8, Q {0,1} ≤ Q {i,j}) →\nQ {0,1} = -18 →\nN = 12 →\n"
            "let A := fun i : Fin 8 => (Finset.univ.erase i).filter fun j => ¬ (9:ℤ) ∣ Q {i,j}\n"
            "let D := fun (i j : Fin 8) (s : V) =>\n  F (insert i (insert j s)) - F (insert j s) - F (insert i s) + F s\n"
            "(∀ i j : Fin 8, i ≠ j → ∀ s : V, s.card = 2 → i ∉ s → j ∉ s →\n"
            "  (3:ℤ) ∣ D i j s - D i j ∅ - ∑ k ∈ s, (D i j {k} - D i j ∅)) →\n"
            "(∀ i j : Fin 8, i ≠ j →\n  (3:ℤ) ∣ (F {i,j}-1) + ∑ k ∈ ({i,j}:V)ᶜ, (F {i,j,k}-1)) →\n"
            + "\n".join(lines) + "\nFalse")
    pinlist = []
    for i in range(2, 8):
        pinlist.append((1, i, True)); pinlist.append((0, i, False))
    for i in range(2, 8):
        for j in range(i + 1, 8):
            pinlist.append((i, j, (i, j) in pins))
    return stmt, pinlist


def demo(kind, out, work):
    stmt, pins = demo_statement(kind)
    opts = {'unit': [[1, 'eq', 1]], 'pins': pins, 'parts': ['core', 'Q3', 'Q4', 'H13', 'H12']}
    c = fq2.build(opts)
    nf = fq2.B_UNIT + len(c.unit_facts)
    glue = glue_text(c, True)
    pn = [f'p{n}' for n in range(len(pins))]
    cases = ['    · exact uf_F F 0 1 1 (by norm_num) (by rw [show ofMask 1 = {0} by decide]; exact h0)']
    for n, (a, b, nd) in enumerate(pins):
        cases.append(f'    · exact uf_Q9{"" if nd else "d"} F 0 {a} {b} (by decide) p{n}')
    main = (f"open Rup in\ntheorem Demo.{kind} : {stmt} := by\n"
            f"  intro V F h0 Q N hF0 hFU hdvd hQi hsing htab hrow hQ8 hmin h18 hN A D hD hH13 {' '.join(pn)}\n"
            "  have hu : ∀ f ∈ unitFacts, FactHolds (xF F 0) f := by\n"
            "    intro f hf\n"
            "    simp only [unitFacts, List.mem_cons, List.not_mem_nil, or_false] at hf\n"
            f"    rcases hf with {' | '.join(['rfl'] * (len(pins) + 1))}\n"
            + "\n".join(cases) + "\n"
            "  have hfs := fqM_facts F 0 unitFacts\n"
            "    (fq_facts F 0 unitFacts hdvd hF0 hFU hQi hsing htab hQ8 hmin h18 hD hH13 hu)\n"
            "  exact SS.refute @CHK@ (xF F 0) fqFactU @NF@ (fun i _ => hfs i) hcn hdm hok chk\n\n"
            f"#print axioms Demo.{kind}\n")
    st, info = pipeline.run(c, work, 'demo_' + kind, glue, main, nf)
    print(st, json.dumps(info))
    if st == 'proof':
        os.replace(info['file'], out)
        return 0
    return {'sat': 3, 'big': 4, 'timeout': 4}.get(st, 1)


def main():
    a = sys.argv[1:]
    work = None
    if '--work' in a:
        i = a.index('--work'); work = a[i + 1]; del a[i:i + 2]
    timeout = 600
    if '--timeout' in a:
        i = a.index('--timeout'); timeout = int(a[i + 1]); del a[i:i + 2]
    stats_only = '--stats-only' in a
    if stats_only:
        a.remove('--stats-only')
    if a and a[0] == '--demo':
        out = a[2]
        return demo(a[1], out, work or os.path.join(os.path.dirname(os.path.abspath(out)), 'cube_work'))
    if len(a) != 2:
        print(__doc__); return 2
    src, out = a
    txt = open(src).read()
    m = re.search(r'theorem\s+(\S+)\s*:(.*?):=\s*by', txt, re.S)
    if not m:
        return 2
    import s6  # canonical S6 route (S6Lib.lean): the A-structure units and their split children
    r = s6.route(m.group(2))
    if r is not None:
        w6 = work or os.path.join(os.path.dirname(os.path.abspath(out)), 'cube_work')
        if r[0] == 'child':          # one-file proof, exit 0
            argv = ['child', r[1], str(r[2]), r[3], out, m.group(1), '--work', w6]
        else:                        # whole unit: lesson-15 split (glue proves case 1 TRI in-file), exit 4
            argv = ['split', r[1], out + '.split', '--work', w6]
        sys.argv = ['s6.py'] + argv
        rc = s6.main()
        if r[0] == 'unit' and rc == 0:
            print('S6 split ready:', out + '.split', '(split_glue.lean + 3 children; judgefit: whole unit SPLIT)')
            return 4
        return rc
    cl = classify(m.group(2))
    if cl is None:
        print('not the FQ template'); return 2
    opts, glue_ok, exact = cl
    work = work or os.path.join(os.path.dirname(os.path.abspath(out)), 'cube_work')
    c = fq2.build(opts)
    name = os.path.basename(os.path.dirname(os.path.abspath(src))) or 'unit'
    nf = fq2.B_UNIT + len(c.unit_facts)
    if glue_ok and not stats_only:
        st, info = pipeline.run(c, work, name, glue_text(c, False), unit_main(m.group(1), m.group(2).strip(), c),
                                nf, timeout=timeout)
    else:
        st, info = pipeline.run(c, work, name, '', '', 0, timeout=timeout, stats_only=True)
    print(st, json.dumps({k: v for k, v in info.items() if k != 'stats'}), 'opts', json.dumps(opts),
          'exact', exact, 'glue', glue_ok)
    if st == 'sat':
        return 3 if exact else 5
    if st in ('big', 'timeout'):
        return 4
    if st == 'proof':
        os.replace(info['file'], out)
        return 0
    if st == 'fits':
        return 0 if (glue_ok and stats_only) else 5
    return 1


if __name__ == '__main__':
    sys.exit(main())
