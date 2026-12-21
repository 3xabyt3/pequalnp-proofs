#!/usr/bin/env python3
# tool: write an OG split (≤ 4 children) that inserts a case chain C1 / ¬C1 ∧ C2 / … / ¬C1 ∧ … ∧ ¬Cm after an anchor hypothesis of a ∀-statement, with the by_cases glue (Split.lean, SplitAx.lean, childK.lean, split.json)
# in: --main Main.lean --template split.json (task's, gives OG.Split name + target check) --anchor TEXT --case C [--case C ...] [--neg N ...] [--test T ...] --intro 'binders hyps' --apply 'args' [--out DIR] [--force]   out: files in DIR (default split_<id12>/), stdout child sizes; exit 1 on anchor/target mismatch
# by: linux-harvest 2026-12-20 (from w2/p0989/build.py, w2/pcef3/build.py, w2/p2037/build.py)
"""Case-chain split emitter for ∀-statements (python3 -I; never runs og, never touches the hub).

child k (k = 1..m+1) = parent statement with ' N1 → … → N(k-1) → Ck →' inserted right after the anchor text
(the last child has only negations).  Ck = --case k, Nk = --neg k (default '¬ Ck'), by_cases tests --test k
(default Ck).  Glue:
    intro hC1 … hC(m+1) <--intro>
    by_cases e1 : T1
    · exact hC1 <--apply> e1
    · by_cases e2 : T2  …
The parent statement P is the theorem body of Main.lean; the template split.json (the task's, under
$OG_HOME/agents/<wN>/tasks/pnp/<id>*/split.json) must end in '(<child 2>) → (P) := by\\n  sorry'
(checked) and gives the theorem name OG.Split.….  --intro / --apply are unit-specific: intro names every ∀ binder
and hypothesis of P up to the anchor (the hC's come first); apply passes the binders and hyps a child needs
before its case hypotheses.  Compile Split.lean (leancq.sh) before handing in.

Example (w2/pcef3):
  emit_case_chain_split.py --main work/w2/autoprove/cef322b0b6b2/Main.lean --template <task>/split.json \\
     --anchor '((10 : Fin 25) ∈ O) →' --case '((1 : Fin 25) ∈ O)' --case '((5 : Fin 25) ∈ O)' \\
     --case '((6 : Fin 25) ∈ O)' --intro 'M z cols hit A B O h1 h2 h3 h4 h5 h6 h7 h8 h9 h10' \\
     --apply 'O h1 h2 h3 h4 h5 h6 h7 h8 h9 h10'
Use --neg '10 ∉ t' style negations / --test '(10 : Fin 25) ∈ t' when the child text uses bare numerals.
"""
import sys, os, re, json, glob, argparse

OG = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))


def parent_statement(main):
    return re.search(r'theorem\s+\S+\s*:\s*(.*?)\s*:=\s*by\b', open(main).read(), re.S).group(1)


def glue(name, children, P, intro, apply_, tests):
    n = len(children)
    hs = ' '.join('hC%d' % k for k in range(1, n + 1))
    head = 'import Mathlib\n\ntheorem %s : %s → (%s) := by\n  intro %s %s\n' % (
        name, ' → '.join('(%s)' % c for c in children), P, hs, intro)
    lines = []
    m = len(tests)
    for k in range(1, m + 1):
        ind = '  ' + '  ' * (k - 1)
        es = ' '.join('e%d' % i for i in range(1, k + 1))
        lines.append('%sby_cases e%d : %s' % (ind if k == 1 else ind[:-2] + '· ', k, tests[k - 1]))
        lines.append('%s· exact hC%d %s %s' % (ind, k, apply_, es))
        if k == m:
            lines.append('%s· exact hC%d %s %s' % (ind, k + 1, apply_, es))
    return head + '\n'.join(lines) + '\n'


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--main', required=True, help='parent Main.lean')
    ap.add_argument('--template', help="task split.json (default: glob $OG_HOME/agents/*/tasks/pnp/<id>*/split.json via --id)")
    ap.add_argument('--id', help='unit id (>= 12 hex) for --template lookup and the default out dir')
    ap.add_argument('--name', help='theorem name if no template')
    ap.add_argument('--anchor', required=True, help='exact text in P after which the case hypotheses go (must occur once)')
    ap.add_argument('--case', action='append', required=True)
    ap.add_argument('--neg', action='append', help='negation text per case (default ¬ C)')
    ap.add_argument('--test', action='append', help='by_cases proposition per case (default C)')
    ap.add_argument('--intro', required=True); ap.add_argument('--apply', required=True)
    ap.add_argument('--out'); ap.add_argument('--force', action='store_true')
    a = ap.parse_args()
    m = len(a.case)
    if not 1 <= m <= 3:
        sys.exit('1..3 --case (2..4 children)')
    negs = a.neg or ['¬ ' + c for c in a.case]
    tests = a.test or list(a.case)
    if len(negs) != m or len(tests) != m:
        sys.exit('--neg / --test need one entry per --case')
    P = parent_statement(a.main)
    if a.template is None and a.id:
        hits = sorted(glob.glob(os.environ.get('OG_HOME', '/nonexistent') + '/agents/*/tasks/pnp/%s*/split.json' % a.id))
        a.template = hits[0] if hits else None
    if a.template:
        tmpl = json.load(open(a.template))['lean']
        k = tmpl.index('(<child 2>) → (') + len('(<child 2>) → (')
        tgt = tmpl[k:].rstrip()
        if not tgt.endswith(') := by\n  sorry') or tgt[:-len(') := by\n  sorry')].strip() != P.strip():
            sys.exit('TARGET MISMATCH: template target != Main.lean statement')
        name = re.search(r'theorem (OG\.Split\.\S+) :', tmpl).group(1)
    elif a.name:
        name = a.name
    else:
        sys.exit('need --template, --id or --name')
    if P.count(a.anchor) != 1:
        sys.exit('ANCHOR occurs %d times' % P.count(a.anchor))
    children = []
    for k in range(m + 1):
        extra = [negs[i] + ' →' for i in range(k)] + ([a.case[k] + ' →'] if k < m else [])
        children.append(P.replace(a.anchor, a.anchor + ' ' + ' '.join(extra)))
    lean = glue(name, children, P, a.intro, a.apply, tests)
    out = a.out or os.path.join(OG, 'split_%s' % (a.id or '')[:12])
    if os.path.exists(os.path.join(out, 'split.json')) and not a.force:
        sys.exit('%s/split.json exists (use --force)' % out)
    os.makedirs(out, exist_ok=True)
    open(os.path.join(out, 'Split.lean'), 'w').write(lean)
    open(os.path.join(out, 'SplitAx.lean'), 'w').write(lean + '\n#print axioms %s\n' % name)
    for n, c in enumerate(children, 1):
        open(os.path.join(out, 'child%d.lean' % n), 'w').write('import Mathlib\n\nexample : Prop := (' + c + ')\n')
    json.dump({'og_split': 1, 'children': children, 'lean': lean}, open(os.path.join(out, 'split.json'), 'w'), ensure_ascii=False)
    print('out', out, 'child chars', [len(c) for c in children], 'lean bytes', len(lean))


if __name__ == '__main__':
    main()
