"""pbr — AG25 cover_exclusion 'P B R' form (port of tools/ag25/coverx_cut; parser, LP model, option groups and
children are coverx_cut's own functions, imported read-only, so certificates and cuts are identical and the census
directory work/kb/cover_exclusion/<id12>/census/ is shared with the live coverx:auto route).
Case = option (maximal block) of the branch slot R t0; branches = F branches; value = certified dual LB > K."""
import os, sys
import numpy as np
CX = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lib')
sys.path.insert(0, CX)
import cx_auto as CA, cx_lp as X, cx_parse as CP  # noqa: E402
from cc_engine import NotShape  # noqa: E402

NAME, FAMILY = 'pbr', 'cover_exclusion'


class Problem:
    def __init__(self, main, slot=None, t0=None):
        try:
            s = CP.parse(main)
        except CP.NotShape as e:
            raise NotShape(str(e))
        if s['vacuous']:
            raise NotShape(f'vacuous statement ({s["vacuous"]}): prove it directly')
        t, cnt = CA.choose_slot(s, slot if t0 is None else t0)
        if t is None:
            raise NotShape(f'no constrained slot with >= 2 options ({cnt})')
        self.spec, self.t0, self.cnt, self.family = s, t, cnt, FAMILY
        self.name, self.stmt, self.lead, self.dropped = s['name'], s['stmt'], s['lead'], s['dropped']
        self.key = CA.model_key(s, t)
        self.cases = X.options(s, t)
        self.branches = X.fbranches(s)
        self.models = {bi: M for bi, M in ((bi, X.Model(s, t, br)) for bi, br in enumerate(self.branches)) if not M.void}
        self.cmap = X.credit_map(self.models)

    def head(self):
        return f'slot R {self.t0} ({CP.slot_desc(self.spec, self.t0)}), option counts {self.cnt}; F {self.spec["F"]}'

    def case_desc(self):
        return f'slot R {self.t0} ({CP.slot_desc(self.spec, self.t0)})'

    def case_rows(self, o):
        return X.g.bits(int(X.base()['P'][o]))
    case_txt = case_rows

    def branch_txt(self, bi):
        return X.br_txt(self.branches[bi])

    def branch_cases(self, bi):
        return X.branch_opts(self.spec, self.t0, self.branches[bi], self.cases)

    def init_closed(self, bi):
        return set(self.cases) if bi not in self.models else set(self.cases) - set(self.branch_cases(bi))

    def K(self, bi, G=None):
        return self.spec['nslot'] - (self.branches[bi][0] is not None)

    def groups(self, bi, opts):
        return CA.first_groups(opts, self.spec, self.t0)

    def _rf(self, bi, cdir):
        return f'{cdir}/root_{self.key}_{bi}.npz'

    def needs_root(self, bi, cdir):
        return not (os.path.exists(self._rf(bi, cdir)) and int(np.load(self._rf(bi, cdir))['n']) == self.models[bi].n)

    def root(self, bi, G, cdir):
        M = self.models[bi]; r = M.root(G)
        return self._res(r['lb'], M.y0, r['exact'], r['grow'], r['sec'], r['rounds'], act=sorted(M.act0))

    def root_done(self, bi, r, cdir):
        for b in ([bi] if r is not None else [b for b in self.models if not self.needs_root(b, cdir)]):
            M = self.models[b]
            if r is None:
                z = np.load(self._rf(b, cdir)); M.act0 = set(int(k) for k in z['act']); M.y0 = z['y']
            else:
                M.act0, M.y0 = set(r['act']), r['y0']
                np.savez_compressed(self._rf(b, cdir), act=np.array(r['act']), y=r['y0'], n=M.n, lb=r['lb'])

    @staticmethod
    def _res(lb, y, exact, grow, sec, rounds, **kw):
        nz = np.nonzero(y > 0)[0]
        return dict(lb=lb, exact=exact, sec=sec, rounds=rounds, y0=y,
                    cert=dict(yidx=nz, yval=y[nz], grow=int(grow), ny=len(y)), **kw)

    def solve(self, bi, G, rounds=25):
        M = self.models[bi]; r = M.solve(G, target=M.K + CA.MARGIN, rounds=rounds)
        return self._res(r['lb'], r['y'], r['exact'], r['grow'], r['sec'], r['rounds'])

    def check(self, bi, G, c):
        M = self.models.get(bi); grow = bool(int(c['grow']))
        if M is None or (grow and M.gcol(G) is None) or int(c['ny']) != M.n + (grow and M.gcol(G) is not None):
            return -1.0
        return X.check_cert(M, G, c['yidx'], c['yval'], grow)

    def credit(self, bi, c):
        return [bj for bj, gok in self.cmap.get(bi, [(bi, True)]) if bj == bi or gok or not int(c['grow'])]

    def sweep(self, bi, c, cases):
        return []

    def children(self, chain):
        return CA.children_for(self.spec, self.t0, chain)

    def glue(self, chain, hc):
        return CA.glue_for(self.spec, self.t0, chain, hc)

    def recut_block(self):
        if any(c[0] == 'row' for c in self.spec['slot'].get(self.t0, [])) and not os.environ.get('CX_RECUT'):
            return f'R {self.t0} already carries row conditions (a coverx child?)'

    def model_json(self):
        s = self.spec
        return {'key': self.key, 't0': self.t0, 'slot': CP.slot_desc(s, self.t0), 'options': len(self.cases),
                'fbranches': [X.br_txt(br) for br in self.branches], 'K': s['nslot'] - (s['F'] is not None),
                'dropped': s['dropped'], 'version': CA.VERSION}

    def low_txt(self, bi, o, v):
        return (f'option R {self.t0} = {self.case_rows(o)} (branch {bi}: {self.branch_txt(bi)}): exact LP {v:.4f} <= K '
                f'{self.K(bi)}')

    def cut_var(self):
        return f'R{self.t0}'

    def cut_extra(self):
        return {'t0': self.t0}

    def row_note(self, res, n):
        s = self.spec
        return (f'cover_exclusion mask {s["Bmask"]} R{self.t0} {CP.slot_desc(s, self.t0)}: coverx {res["children"]}-child '
                f'cut by R{self.t0} rows {"/".join(map(str, res["chain"]))} (all {n} options x {len(self.branches)} '
                f'branches residual LP > K)')
