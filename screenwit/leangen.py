"""screenwit.leangen: witness + parsed statement -> kernel-checked Lean refutation file (¬ statement)."""
import hashlib, re, model

def vec(v): return '![' + ', '.join(str(t) for t in v) + ']'
def mat(m, matrix):
    if matrix: return '!![' + '; '.join(', '.join(str(t) for t in r) for r in m) + ']'
    return '![' + ', '.join(vec(r) for r in m) + ']'

def mdef(name, Ms, matrix):
    T = 'Matrix (Fin 3) (Fin 3) ℤ' if matrix else 'Fin 3 → Fin 3 → ℤ'
    return (f"def {name} : Option (Fin 3) × Bool → {T}\n"
            f"  | (none, false) => {mat(Ms[0], matrix)}\n"
            f"  | (none, true) => {mat(Ms[1], matrix)}\n"
            f"  | (some c, false) => ![{', '.join(mat(Ms[2 + 2 * c], matrix) for c in range(3))}] c\n"
            f"  | (some c, true) => ![{', '.join(mat(Ms[3 + 2 * c], matrix) for c in range(3))}] c\n")

DEC = 'decide +kernel'

def fit_proof(spec, side, W, kind):
    S = W[side]; r = spec['sides'][side]['r']; p = spec['sides'][side]['p']
    if kind == 'fitrp':
        cs = []
        for c in range(3):
            a = '![' + ', '.join(vec(S['a'][c][k]) for k in range(2)) + ']'
            b = '![' + ', '.join(vec(S['b'][c][k]) for k in range(2)) + ']'
            h = vec(S['h'][c])
            cs.append(f'⟨{a}, {b}, {h}, by {DEC}⟩')
        return f"⟨{vec(S['u'])}, {vec(S['v'])}, by {DEC}, by\n      intro c; fin_cases c\n      exacts [{', '.join(cs)}]⟩"
    else:
        cs = []
        for c in range(3):
            # ps: one rank-1 update; h applies on the v side if p else on the u side
            h = S['h'][c][0]
            cs.append(f"⟨by erw [Matrix.det_fin_three]; {DEC}, {vec(S['a'][c][0])}, {vec(S['b'][c][0])}, {h}, by {DEC}⟩")
        return f"⟨{vec(S['u'])}, {vec(S['v'])}, by {DEC}, by\n      intro c; fin_cases c\n      exacts [{', '.join(cs)}]⟩"

def words_proof(spec):
    wd = spec['words']
    bound = [x for x in (wd['rej'], wd['acc']) if x is not None]
    if wd['rej'] is None or wd['acc'] is None: return None
    L = max(bound)
    if L > 3: return None
    names = ['a', 'b', 'd']
    pat = 'w'
    for i in reversed(range(L + 1)):
        pat = '_ | ⟨%s, %s⟩' % (['a', 'b', 'd', 'e'][i], pat)
    lines = ['by', '      intro w', '      rcases w with ' + pat]
    for n in range(L + 1):
        lines.append('      · ' + (('revert ' + ' '.join(names[:n]) + '; ') if n else '') + 'beta_reduce; ' + DEC)
    lines.append('      · beta_reduce; intros')
    lines.append('        first')
    lines.append('          | (exfalso; simp only [List.length_cons] at *; omega)')
    lines.append('          | (refine ⟨fun hl => ?_, fun hl => ?_⟩ <;> exfalso <;> simp only [List.length_cons] at hl <;> omega)')
    lines.append('          | (exfalso; simp_all; done)')
    return '\n'.join(lines)

def conj_proof(spec, node, W):
    k = node['kind']
    if k == 'and':
        return '⟨' + ', '.join(conj_proof(spec, c, W) for c in node['ch']) + '⟩'
    if k == 'fit':
        return fit_proof(spec, node['side'], W, node['fitkind'])
    if k == 'words':
        p = words_proof(spec)
        if p is None: raise ValueError('word condition is not bounded by length <= 3: no finite Lean refutation')
        return p
    if k == 'det':
        return f'by erw [Matrix.det_fin_three]; {DEC}'
    if k == 'minor':
        return f'by intro c; fin_cases c <;> {DEC}'
    return f'by {DEC}'

def generate(spec, W, theorem=None):
    matrix = False  # function-typed defs: Decidable synthesis fails on Matrix-typed defs (tested)
    Ms = model.mats(spec, W)
    ns = 'SW' + hashlib.sha1(spec['statement'].encode()).hexdigest()[:8].upper()
    thm = theorem or (ns + '.refute')
    out = ["import Mathlib", "", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "set_option synthInstance.maxHeartbeats 0", "set_option synthInstance.maxSize 1000000", "", f"namespace {ns}", ""]
    out.append(mdef('Am', Ms['A'], matrix)); out.append(mdef('Bm', Ms['B'], matrix))
    out.append(f"def x0 : Fin 3 → ℤ := {vec(W['x'])}")
    out.append(f"def y0 : Fin 3 → ℤ := {vec(W['y'])}")
    if spec['score'] == 'p2':
        P = '![' + ', '.join('![' + ', '.join(vec(W['P'][c][k]) for k in range(2)) + ']' for c in range(3)) + ']'
        Q = '![' + ', '.join('![' + ', '.join(vec(W['Q'][c][k]) for k in range(2)) + ']' for c in range(3)) + ']'
        out.append(f'def P0 : Fin 3 → Fin 2 → Fin 3 → ℤ := {P}')
        out.append(f'def Q0 : Fin 3 → Fin 2 → Fin 3 → ℤ := {Q}')
        wits = 'Am, Bm, x0, y0, P0, Q0'
    else:
        C = '![' + ', '.join(mat(W['C'][c], matrix) for c in range(3)) + ']'
        T = 'Matrix (Fin 3) (Fin 3) ℤ' if matrix else 'Fin 3 → Fin 3 → ℤ'
        out.append(f'def C0 : Fin 3 → {T} := {C}')
        wits = 'Am, Bm, x0, y0, C0'
    out += ['', f'end {ns}', '']
    body = conj_proof(spec, {'kind': 'and', 'ch': spec['conj']}, W)
    if len(spec['conj']) == 1: body = conj_proof(spec, spec['conj'][0], W)
    out.append(f'open {ns} in')
    out.append(f'theorem {thm} : ¬ ({spec["statement"].strip()}) := by')
    out.append('  intro H')
    out.append('  apply H')
    out.append('  clear H')
    out.append(f'  exact ⟨{wits}, {body}⟩')
    return '\n'.join(out) + '\n'
