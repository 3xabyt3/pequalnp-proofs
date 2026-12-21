#!/usr/bin/env python3
"""s6.py - canonical route for the FQ units with the A-structure (bfe91ca205fd: F {0} = 1, f0a0cc0604c2: F {0} != 1)
(python3 -I; tools/cube, 2026-12-17, idea #5 step 2).

The FQ hypotheses are invariant under relabelling {2..7} (S6Lib.lean: `S6.core_map`); the A-structure makes the
non-9-divisible pairs inside {2..7} a 2-regular graph, i.e. a hexagon or two triangles; `S6.canon` (kernel decide)
moves it to the canonical HEX = 2-3-4-5-6-7-2 or TRI = 234 + 567.  So each unit = 2 (a = 0 / 1) x 2 (HEX / TRI)
canonical cases, each a pinned CSP (the demo route of gen.py) of ~1.2 M hint literals.

  s6.py stats eq|ne [--work W]              CaDiCaL + emit --stats-only on the 4 cases (hint literals)
  s6.py case eq|ne A HEX|TRI OUT [--work W] one Lean file: S6Lib + this case's theorem `S6.case_<u>_<A>_<G>`
  s6.py glue eq|ne OUT                      Lean file: S6Lib + the unit theorem from the 4 case statements
                                            (hypotheses `S6.CaseStmt`), no RUP part (light compile)
  s6.py full eq|ne OUT [--work W]           one Lean file with all 4 cases + the unit theorem (exit 4 if > 7.5 M;
                                            ~4.1 M hint literals: kernel-valid but > the judge's 900 s, use split)
  s6.py split eq|ne DIR [A G]               lesson-15 split: DIR/split_glue.lean proves the unit from 3 children
                                            (child*_*.txt, split.json) with case (A, G) (default 1 TRI) in-file
  s6.py child eq|ne A HEX|TRI OUT [NAME]    one-file proof of a split child statement (theorem NAME)
  s6.py route STMT_TEXT                     -> 'unit u' / 'child u A G' / 'none' (used by gen.py)
"""
import json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fq2  # noqa: E402
import pipeline  # noqa: E402

GRAPHS = {
    'HEX': [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (2, 7)],
    'TRI': [(2, 3), (3, 4), (2, 4), (5, 6), (6, 7), (5, 7)],
}
UNITS = {'eq': ('bfe91ca205fd', '(F {0} = 1)'), 'ne': ('f0a0cc0604c2', '¬ (F {0} = 1)')}


def pins_of(a, g):
    """all 27 pairs except {0,1}: (i, j, nd)"""
    b = 1 - a
    p = []
    for i in range(2, 8):
        p.append((a, i, True)); p.append((b, i, False))
    for i in range(2, 8):
        for j in range(i + 1, 8):
            p.append((i, j, (i, j) in GRAPHS[g]))
    return sorted(p)


def build(u, a, g):
    opts = {'unit': [[1, 'eq' if u == 'eq' else 'ne', 1]], 'pins': pins_of(a, g),
            'parts': ['core', 'Q3', 'Q4', 'H13', 'H12']}
    return fq2.build(opts)


def cname(u, a, g):
    return f'C{u}{a}{g}'


def case_main(u, a, g, c):
    """the case theorem; @CHK@ / @NF@ filled by pipeline.run"""
    nm = cname(u, a, g)
    lines = []
    for _, kind in c.unit_facts:
        if kind[0] == 'F':
            if kind[2] == 'eq':
                lines.append('    · exact uf_F F 0 1 1 (by norm_num) (by rw [show ofMask 1 = {0} by decide]; exact h0)')
            else:
                lines.append('    · exact uf_Fne F 0 1 1 (by norm_num) (by rw [show ofMask 1 = {0} by decide]; exact h0)')
        else:
            _, x, y, nd = kind
            if nd:
                lines.append(f'    · exact uf_Q9 F 0 {x} {y} (by decide) ((hp {x} {y} (by decide)).mpr (by decide))')
            else:
                lines.append(f'    · exact uf_Q9d F 0 {x} {y} (by decide) (S6.pin_d (hp {x} {y} (by decide)) (by decide))')
    n = len(c.unit_facts)
    return (f"open Rup Rup.{nm} in\ntheorem S6.case_{u}_{a}_{g} : S6.CaseStmt S6.U{u} (fun _ => True) {a} S6.{g} := by\n"
            "  intro F hc _ h0 hp\n"
            "  obtain ⟨hdvd, hF0, hFU, hQi, hsing, htab, hQ8, hmin, h18, hD, hH13⟩ := hc\n"
            "  have hu : ∀ f ∈ unitFacts, FactHolds (xF F 0) f := by\n"
            "    intro f hf\n"
            "    simp only [unitFacts, List.mem_cons, List.not_mem_nil, or_false] at hf\n"
            f"    rcases hf with {' | '.join(['rfl'] * n)}\n" + "\n".join(lines) + "\n"
            "  have hfs := fqM_facts F 0 unitFacts\n"
            "    (fq_facts F 0 unitFacts hdvd hF0 hFU hQi hsing htab hQ8 hmin h18 hD hH13 hu)\n"
            "  exact SS.refute @CHK@ (xF F 0) fqFactU @NF@ (fun i _ => hfs i) hcn hdm hok chk\n\n")


def run_case(u, a, g, work, stats_only=False, timeout=900, log=print):
    c = build(u, a, g)
    nm = cname(u, a, g)
    nf = fq2.B_UNIT + len(c.unit_facts)
    if stats_only:
        return pipeline.run(c, work, nm, '', '', 0, timeout=timeout, stats_only=True, log=log)
    return pipeline.run(c, work, nm, '@GLUE@', case_main(u, a, g, c), nf, timeout=timeout, log=log)


def uf_defs(c):
    uf = '[' + ', '.join(t for t, _ in c.unit_facts) + ']'
    return (f"noncomputable section\ndef unitFacts : List Fact := {uf}\n"
            "def fqFactU : Nat → Fact := fqFactM unitFacts\nend\n")


def split_file(path, nm, c):
    """pipeline output -> (lib text = RupLib + CubeLib, case text in namespace Rup.<nm>)"""
    t = open(path).read()
    lib_end = t.index('\nnamespace Rup\n', t.index('end Rup\n'))   # second `namespace Rup` = data part
    lib_part = t[:lib_end + 1]
    rest = t[lib_end + 1:]
    gi = rest.index('@GLUE@')
    data1, data2 = rest[:gi], rest[gi + len('@GLUE@'):]
    # data1 = emitted T/p/g/chk (namespace Rup ... end Rup) + '\n' + CubeLib (lib) + '\n'
    cl = open(os.path.join(HERE, 'CubeLib.lean')).read()
    assert cl in data1
    ci = data1.index(cl)
    emitted, cubelib = data1[:ci], cl
    ren = lambda s: s.replace('namespace Rup\n', f'namespace Rup.{nm}\n').replace('end Rup\n', f'end Rup.{nm}\n')
    # data2 starts with '\nnamespace Rup\n\nnoncomputable section\n\n'; put unitFacts/fqFactU first
    d2 = data2.replace('\nnamespace Rup\n\nnoncomputable section\n\n',
                       f'\nnamespace Rup\n\n{uf_defs(c)}\nnoncomputable section\n\n', 1)
    # the main theorem (after the last 'end Rup') stays outside the namespace
    k = d2.rindex('end Rup\n')
    case_text = ren(emitted) + ren(d2[:k + len('end Rup\n')]) + d2[k + len('end Rup\n'):]
    return lib_part + '\n' + cubelib + '\n', case_text


def glue_lib():
    return (open(os.path.join(HERE, 'FQGlue.lean')).read() + '\n' + open(os.path.join(HERE, 'S6Lib.lean')).read())


def main():
    a = sys.argv[1:]
    work = os.path.join(HERE, 'out', 's6_work')
    if '--work' in a:
        i = a.index('--work'); work = a[i + 1]; del a[i:i + 2]
    cmd = a[0]
    if cmd == 'stats':
        u = a[1]
        res = {}
        for A in (0, 1):
            for g in ('HEX', 'TRI'):
                st, info = run_case(u, A, g, work, stats_only=True)
                res[cname(u, A, g)] = (st, info.get('hint_lits'))
                print(cname(u, A, g), st, json.dumps({k: v for k, v in info.items() if k != 'stats'}), flush=True)
        print(json.dumps(res))
        return 0
    if cmd == 'case':
        u, A, g, out = a[1], int(a[2]), a[3], a[4]
        name = a[5] if len(a) > 5 else None
        c = build(u, A, g)
        st, info = run_case(u, A, g, work)
        print(st, json.dumps({k: v for k, v in info.items() if k != 'stats'}), flush=True)
        if st != 'proof':
            return {'sat': 3, 'big': 4, 'timeout': 4}.get(st, 1)
        lib, case_text = split_file(info['file'], cname(u, A, g), c)
        with open(out, 'w') as f:
            f.write(lib + glue_lib() + '\n' + case_text + f'\n#print axioms S6.case_{u}_{A}_{g}\n')
        os.remove(info['file'])
        return 0
    if cmd == 'route':
        print(route(open(a[1]).read()))
        return 0
    if cmd == 'split':
        # split u OUTDIR [A G]: glue file with the in-glue case (default: the smallest, a = 1 TRI) + 3 children
        u, outd = a[1], a[2]
        inglue = (int(a[3]), a[4]) if len(a) > 4 else (1, 'TRI')
        kids = [(A, g) for A in (0, 1) for g in ('HEX', 'TRI') if (A, g) != inglue]
        os.makedirs(outd, exist_ok=True)
        for k, (A, g) in enumerate(kids):
            with open(os.path.join(outd, f'child{k + 1}_{u}_{A}_{g}.txt'), 'w') as f:
                f.write(child_stmt(u, A, g) + '\n')
        c = build(u, *inglue)
        st, info = run_case(u, inglue[0], inglue[1], work)
        print(st, json.dumps({k: v for k, v in info.items() if k != 'stats'}), flush=True)
        if st != 'proof':
            return {'sat': 3, 'big': 4, 'timeout': 4}.get(st, 1)
        lib, case_text = split_file(info['file'], cname(u, *inglue), c)
        os.remove(info['file'])
        with open(os.path.join(outd, 'split_glue.lean'), 'w') as f:
            f.write(lib + glue_lib() + '\n' + case_text + '\n' + split_main(u, inglue, kids))
        with open(os.path.join(outd, 'split.json'), 'w') as f:
            json.dump({'og_split': 1, 'children': [child_stmt(u, A, g) for A, g in kids],
                       'lean': '(split_glue.lean: replace OG.Split.S_PLACEHOLDER_* and the header by the task split.json header)',
                       'in_glue': list(inglue), 'hint_lits_in_glue': info['hint_lits']}, f, ensure_ascii=False, indent=1)
        return 0
    if cmd == 'child':
        # child u A G OUT: one-file proof of a split child (case theorem + glue)
        u, A, g, out = a[1], int(a[2]), a[3], a[4]
        name = a[5] if len(a) > 5 else None
        c = build(u, A, g)
        st, info = run_case(u, A, g, work)
        print(st, json.dumps({k: v for k, v in info.items() if k != 'stats'}), flush=True)
        if st != 'proof':
            return {'sat': 3, 'big': 4, 'timeout': 4}.get(st, 1)
        lib, case_text = split_file(info['file'], cname(u, A, g), c)
        os.remove(info['file'])
        with open(out, 'w') as f:
            f.write(lib + glue_lib() + '\n' + case_text + '\n' + child_glue(u, A, g, 0).split('theorem S6.child_')[0]
                    + child_main(u, A, g, name))
        return 0
    if cmd == 'glue':
        u, out = a[1], a[2]
        with open(out, 'w') as f:
            f.write('import Mathlib\n\nset_option Elab.async false\n\n' + open(os.path.join(HERE, 'S6Lib.lean')).read()
                    + '\n' + unit_theorem(u, None))
        return 0
    if cmd == 'full':
        u, out = a[1], a[2]
        lib, cases, tot = None, [], 0
        for A in (0, 1):
            for g in ('HEX', 'TRI'):
                c = build(u, A, g)
                st, info = run_case(u, A, g, work)
                print(cname(u, A, g), st, info.get('hint_lits'), flush=True)
                if st != 'proof':
                    return {'sat': 3, 'big': 4, 'timeout': 4}.get(st, 1)
                tot += info['hint_lits']
                l, ct = split_file(info['file'], cname(u, A, g), c)
                lib = lib or l
                cases.append(ct)
                os.remove(info['file'])
        with open(out, 'w') as f:
            f.write(lib + glue_lib() + '\n' + '\n'.join(cases) + '\n' + unit_theorem(u, 'thm'))
        print('total hint literals', tot)
        return 0 if tot <= pipeline.MAX_HLITS else 4
    print(__doc__)
    return 2


def unit_theorem(u, mode):
    """mode None: the 4 case statements are hypotheses; 'thm': they are the theorems S6.case_*"""
    uid, h0 = UNITS[u]
    stmt = open(os.path.join(HERE, 'stmts', uid + '.txt')).read().strip()
    cs = [f'S6.case_{u}_{A}_{g}' for A in (0, 1) for g in ('HEX', 'TRI')]
    if mode is None:
        hyps = ' '.join(f'(c{k} : S6.CaseStmt S6.U{u} (fun _ => True) {A} S6.{g})' for k, (A, g) in
                        enumerate((A, g) for A in (0, 1) for g in ('HEX', 'TRI')))
        args = ' '.join(f'c{k}' for k in range(4))
        name = f'S6.unit_{u}_of_cases'
        head = f'theorem {name} {hyps} :\n'
    else:
        args = ' '.join(cs)
        name = f'OG.unit_{uid}'
        head = f'theorem {name} :\n'
    u0 = 'S6.Ueq' if u == 'eq' else 'S6.Une'
    return (head + stmt + ' := by\n'
            '  intro V F hu Q N h0 hU hdvd hQi hsing htab hrow hQ8 hmin h18 hN A D hD hH13 hA\n'
            f'  exact S6.reduce {u0} (fun _ => True) S6.inv_true F ⟨hdvd, h0, hU, hQi, hsing, htab, hQ8, hmin, h18, hD, hH13⟩\n'
            f'    trivial hu hA {args}\n\n'
            f'#print axioms {name}\n')


def pin_set(A, g):
    """the pairs (i, j), i < j, with Q {i,j} not divisible by 9 in canonical case (A, g)"""
    return sorted([(A, k) for k in range(2, 8)] + GRAPHS[g])


def child_stmt(u, A, g):
    """the unit statement with the A-structure replaced by the canonical pins (no `match`, leading text verbatim)"""
    uid, _ = UNITS[u]
    stmt = open(os.path.join(HERE, 'stmts', uid + '.txt')).read().strip()
    k = stmt.index('(∃ a b : Fin 8,')
    S = ', '.join(f'({i}, {j})' for i, j in pin_set(A, g))
    return (stmt[:k] + '(∀ i j : Fin 8, i < j → (¬ (9:ℤ) ∣ Q {i, j} ↔ (i, j) ∈\n'
            f'  ({{{S}}} : Finset (Fin 8 × Fin 8)))) → False')


def child_glue(u, A, g, idx):
    """lemmas: pins as a Finset <-> pat; a proof of the child statement => CaseStmt u0 Extra A g"""
    S = ', '.join(f'({i}, {j})' for i, j in pin_set(A, g))
    return (f"theorem S6.patS_{A}{g} : ∀ i j : Fin 8, i < j → (S6.pat {A} S6.{g} i j = true ↔ (i, j) ∈\n"
            f"    ({{{S}}} : Finset (Fin 8 × Fin 8))) := by\n  decide +kernel\n\n"
            f"theorem S6.child_{u}_{A}_{g} (hch : {child_stmt(u, A, g)}) :\n"
            f"    S6.CaseStmt S6.U{u} S6.Extra {A} S6.{g} := by\n"
            "  intro F hc hx hu hp\n"
            "  obtain ⟨hdvd, h0, hU, hQi, hsing, htab, hQ8, hmin, h18, hD, hH13⟩ := hc\n"
            "  exact hch F hu h0 hU hdvd hQi hsing htab hx.1 hQ8 hmin h18 hx.2 hD hH13\n"
            f"    (fun i j hij => (hp i j hij).trans (S6.patS_{A}{g} i j hij))\n\n")


def child_main(u, A, g, name=None):
    """one-file proof of a child (the case theorem + glue)"""
    name = name or f'OG.child_{u}_{A}_{g}'
    return (f"theorem {name} : {child_stmt(u, A, g)} := by\n"
            "  intro V F hu Q N h0 hU hdvd hQi hsing htab hrow hQ8 hmin h18 hN A D hD hH13 hp\n"
            f"  exact S6.case_{u}_{A}_{g} F ⟨hdvd, h0, hU, hQi, hsing, htab, hQ8, hmin, h18, hD, hH13⟩ trivial hu\n"
            f"    (fun i j hij => (hp i j hij).trans (S6.patS_{A}{g} i j hij).symm)\n\n"
            f"#print axioms {name}\n")


def split_main(u, inglue, kids):
    """split theorem: children -> unit statement; the in-glue case is proved in this file"""
    uid, _ = UNITS[u]
    stmt = open(os.path.join(HERE, 'stmts', uid + '.txt')).read().strip()
    u0 = 'S6.Ueq' if u == 'eq' else 'S6.Une'
    hyps = ' → '.join('(' + child_stmt(u, A, g) + ')' for A, g in kids)
    L = [child_glue(u, A, g, k) for k, (A, g) in enumerate(kids)]
    names = {}
    for k, (A, g) in enumerate(kids):
        names[(A, g)] = f'(S6.child_{u}_{A}_{g} ch{k})'
    A0, g0 = inglue
    names[inglue] = f'(S6.case_weaken {u0} S6.Extra {A0} S6.{g0} S6.case_{u}_{A0}_{g0})'
    args = ' '.join(names[(A, g)] for A in (0, 1) for g in ('HEX', 'TRI'))
    L.append(f"theorem OG.Split.S_PLACEHOLDER_{uid} : {hyps} →\n({stmt}) := by\n"
             f"  intro {' '.join(f'ch{k}' for k in range(len(kids)))}\n"
             "  intro V F hu Q N h0 hU hdvd hQi hsing htab hrow hQ8 hmin h18 hN A D hD hH13 hA\n"
             f"  exact S6.reduce {u0} S6.Extra S6.inv_extra F ⟨hdvd, h0, hU, hQi, hsing, htab, hQ8, hmin, h18, hD, hH13⟩\n"
             f"    ⟨hrow, hN⟩ hu hA {args}\n\n#print axioms OG.Split.S_PLACEHOLDER_{uid}\n")
    return ''.join(L)


def _norm(t):
    return re.sub(r'\s+', ' ', t).strip()


def route(stmt):
    """statement text -> ('unit', u) | ('child', u, A, g) | None"""
    n = _norm(stmt)
    for u, (uid, _) in UNITS.items():
        p = os.path.join(HERE, 'stmts', uid + '.txt')
        if os.path.exists(p) and _norm(open(p).read()) == n:
            return ('unit', u)
        for A in (0, 1):
            for g in GRAPHS:
                if os.path.exists(p) and _norm(child_stmt(u, A, g)) == n:
                    return ('child', u, A, g)
    return None


if __name__ == '__main__':
    sys.exit(main())
