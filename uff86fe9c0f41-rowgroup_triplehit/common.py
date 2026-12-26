# shared data for ff86 consult scripts (copy of wclass_pairs.py setup)
import struct, json
import numpy as np
mask = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
Z = np.array([[0 if (mask[i] >> j) & 1 else 1 for j in range(30)] for i in range(25)], bool)
raw = open('blocks.bin', 'rb').read()
n = struct.unpack_from('<I', raw)[0]; v = np.frombuffer(raw, dtype='<u4', count=2 * n, offset=4).astype(np.int64)
U = v[0::2]; Lc = v[1::2]
Rb = ((U[:, None] >> np.arange(25)) & 1).astype(bool); Cb = ((Lc[:, None] >> np.arange(30)) & 1).astype(bool)
nr = Rb.sum(1); nc = Cb.sum(1)
Arows = [0, 1, 5, 6, 13, 23]
Am = np.zeros((25, 30), bool); cA = Z[Arows].all(0); Am[np.ix_(Arows, np.where(cA)[0])] = True
F = Z & ~Am; nF = int(F.sum()); fid = -np.ones((25, 30), int); fid[F] = np.arange(nF)
Rf = Rb.astype(np.float32); Cf = Cb.astype(np.float32)
def loads(Y):
    return (Rf * (Cf @ Y.T.astype(np.float32))).sum(1)
def bm(rs):
    m = np.zeros((25, 30), bool); c = Z[list(rs)].all(0); m[np.ix_(list(rs), np.where(c)[0])] = True; return m
def cellvec(k):
    return fid[np.outer(Rb[k], Cb[k]) & F]
PAIRS = json.load(open(__import__('os').environ.get('TRIPLEHIT_PAIRS', 'pairs.json')))
def pool_mask(W, H):
    Wm = np.zeros(30, bool); Wm[list(W)] = True
    hrow = Rb[:, list(H)].any(1)
    return (nr >= 2) & (nc >= 1) & ~(hrow & Cb[:, Wm].any(1)) & ~(Rb[:, 0] & Cb[:, 2])
