"""cc_box.py — ctypes wrapper of cc_dfs.so (exact enumeration of boxes S x c(S) over the 25 x 30 AG25 zero pattern).
Builds cc_dfs.so from cc_dfs.c on first use (gcc -O2)."""
import ctypes, os, subprocess
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SO = HERE + '/cc_dfs.so'
_L = [None]


def lib():
    if _L[0] is None:
        src = HERE + '/cc_dfs.c'
        if not os.path.exists(SO) or os.path.getmtime(SO) < os.path.getmtime(src):
            subprocess.check_call(['gcc', '-O2', '-shared', '-fPIC', '-o', SO + '.tmp', src]); os.replace(SO + '.tmp', SO)
        L = ctypes.CDLL(SO)
        dp, up = ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_uint32)
        L.cc_enum.argtypes = [dp, dp, up, ctypes.c_uint32, ctypes.c_double, ctypes.c_double, ctypes.c_int, up, up, dp,
                              dp, ctypes.c_long, ctypes.POINTER(ctypes.c_long)]
        L.cc_enum.restype = ctypes.c_long
        _L[0] = L
    return _L[0]


def enum(W, Zrow, rows, cap, A=None, acap=0.0, kmax=4000, nodemax=0):
    """violators S (val > cap [and a-load <= acap]) of the box function W (25 x 30): returns (count, [(val, S, C)], vmax,
    nodes); count -1 = node limit hit (incomplete)."""
    W = np.ascontiguousarray(W, dtype=np.float64).reshape(25 * 30)
    Ap = None
    if A is not None:
        A = np.ascontiguousarray(A, dtype=np.float64).reshape(25 * 30)
        Ap = A.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    Z = np.array(Zrow, dtype=np.uint32)
    os_ = np.zeros(kmax, np.uint32); oc = np.zeros(kmax, np.uint32); ov = np.zeros(kmax)
    vm = ctypes.c_double(); nd = ctypes.c_long()
    n = lib().cc_enum(W.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), Ap, Z.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                      ctypes.c_uint32(rows), cap, acap, kmax, os_.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                      oc.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), ov.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                      ctypes.byref(vm), nodemax, ctypes.byref(nd))
    k = min(max(n, 0), kmax)
    out = sorted(((float(ov[t]), int(os_[t]), int(oc[t])) for t in range(k)), reverse=True)
    return n, out, vm.value, nd.value
