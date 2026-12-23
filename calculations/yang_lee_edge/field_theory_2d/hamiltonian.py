"""Ising field theory in two dimensions at complex temperature and complex field: Hamiltonian on a circle in a truncated free-fermion space.

    H = H_FF(m) + h * int_0^R sigma(x) dx           (conventions of Fonseca-Zamolodchikov hep-th/0112167)
    m > 0: ordered phase.   F(m,h) = lim E_0/R = (m^2/8 pi) log m^2 + |h|^{16/15} Phi(m/|h|^{8/15}).

Zero-momentum, parity-even (x -> -x) sector.  Basis of the free Majorana fermion of mass M = +m (Re m > 0, NS even / R even)
or M = -m (Re m < 0, NS even / R odd); Re M > 0 always, M may be complex.  All matrix elements are analytic in M:
    <{k}|sigma(0)|{n}> = S(R) sbar M^{1/8} prod_s e^{-kappa_s}/sqrt(R w_s) prod_t e^{+kappa_t}/sqrt(R w_t)
         prod_{s<s'} (p_s-p_s')/(w_s+w_s') prod_{t<t'} (p_t-p_t')/(w_t+w_t') prod_{s,t} (w_s+w_t)/(p_s-p_t)
    kappa_p = int dp'/(2 pi w') M^2/(w w' - p p') log tanh(R w'/2),        w = sqrt(p^2+M^2), Re w > 0
    log S   = -(R^2/4 pi^2) int_0^oo int_0^oo dp1 dp2 p1 p2/(w1 w2 sinh(R w1) sinh(R w2)) log|(p1-p2)/(p1+p2)|
(the sign of the last exponent follows from S -> (2 pi)^{1/8}/(sbar (MR)^{1/8}) at MR -> 0).
Truncation: level (sum of positive momentum numbers = sum of |negative| ones) <= L.  States are sorted by level, so every
smaller truncation is a leading sub-block.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')
import numpy as np
from math import pi

SBAR = 1.357838341706595496          # 2^{1/12} e^{-1/8} A^{3/2}


# ---------------------------------------------------------------------------------------------------- basis
def _sets(total, parts_step, first):
    """all sets of distinct parts from {first, first+step, ...} with given sum (integers, units of 1/2)"""
    out = []

    def rec(rem, minpart, cur):
        if rem == 0:
            out.append(tuple(cur))
            return
        p = minpart
        while p <= rem:
            cur.append(p)
            rec(rem - p, p + parts_step, cur)
            cur.pop()
            p += parts_step
    rec(total, first, [])
    return out


class Basis:
    """parity-even zero-momentum states up to level Lmax.  sector: 'NS', 'Re' (Ramond even), 'Ro' (Ramond odd)"""

    def __init__(self, Lmax, sector):
        self.Lmax, self.sector = Lmax, sector
        if sector == 'NS':
            modes = [k for k in range(-2 * Lmax + 1, 2 * Lmax, 2)]          # 2k, odd
            levels = range(0, 2 * Lmax + 1)                                   # 2*level
            step, first = 2, 1
        else:
            modes = [k for k in range(-2 * Lmax, 2 * Lmax + 1, 2)]            # 2n, even
            levels = range(0, 2 * Lmax + 1, 2)
            step, first = 2, 2
        self.modes2 = np.array(modes)
        idx = {k: i for i, k in enumerate(modes)}
        occ, occP, sym, lev = [], [], [], []
        for l2 in levels:
            S = _sets(l2, step, first)
            for i, A in enumerate(S):
                for j in range(i, len(S)):
                    B = S[j]
                    row = np.zeros(len(modes), dtype=np.int8)
                    rowP = np.zeros(len(modes), dtype=np.int8)
                    for a in A:
                        row[idx[a]] = 1
                        rowP[idx[-a]] = 1
                    for b in B:
                        row[idx[-b]] = 1
                        rowP[idx[b]] = 1
                    n = len(A) + len(B)
                    if sector == 'Re' and n % 2 == 1:
                        row[idx[0]] = rowP[idx[0]] = 1
                    if sector == 'Ro' and n % 2 == 0:
                        row[idx[0]] = rowP[idx[0]] = 1
                    occ.append(row)
                    occP.append(rowP)
                    sym.append(i == j)
                    lev.append(l2 / 2)
        self.occ = np.array(occ, dtype=float)
        self.occP = np.array(occP, dtype=float)
        self.sym = np.array(sym)
        self.lev = np.array(lev)
        self.dim = len(lev)

    def dim_at(self, L):
        return int(np.searchsorted(self.lev, L + 1e-9, side='right'))


# ------------------------------------------------------------------------------------- finite-volume functions
def _grid(M, R, n=6000):
    """grid in u = log p resolving M and 1/R"""
    lo = np.log(min(abs(M), 1 / R)) - 22.0
    hi = np.log(60.0 / R + 3 * abs(M))
    # upper end: Re(R w) ~ 45
    u = np.linspace(lo, hi, n)
    return u, u[1] - u[0]


def omega(p, M):
    return np.sqrt(p * p + M * M + 0j)


def logS(M, R, n=6000):
    u, du = _grid(M, R, n)
    p = np.exp(u)
    w = omega(p, M)
    x = R * w
    small = np.exp(-x)
    f = p * p / w * 2 * small / (1 - small * small)
    # convolution with -log|tanh(u/2)| : Fourier transform (pi/k) tanh(pi k/2)
    N = 1
    while N < 4 * n:
        N *= 2
    F = np.fft.fft(f, N)
    k = 2 * pi * np.fft.fftfreq(N, d=du)
    with np.errstate(divide='ignore', invalid='ignore'):
        K = np.where(k == 0, pi * pi / 2, pi / np.where(k == 0, 1, k) * np.tanh(pi * k / 2))
    conv = np.fft.ifft(F * K)[:n]
    # correct the band-limit (kernel sampled in Fourier space is exact for the continuous convolution of a smooth f)
    return R * R / (4 * pi * pi) * np.sum(f * conv) * du


def kappa(ps, M, R, n=6000):
    u, du = _grid(M, R, n)
    p = np.exp(u)
    w = omega(p, M)
    L = np.log(np.tanh(R * w / 2))
    big = (R * w).real > 30
    L = np.where(big, -2 * np.exp(-R * w), L)
    res = []
    for q in np.atleast_1d(ps):
        wq = omega(q, M)
        # M^2/(wq w - q p) + M^2/(wq w + q p) = 2 wq w/(q^2 + p^2 + M^2)  (p' > 0 and p' < 0 together)
        res.append(np.sum(p * wq / (q * q + p * p + M * M) * L) * du / pi)
    return np.array(res)


def casimir(M, R, n=20000):
    """-(1/2 pi) int dp log(1 +- e^{-R w}):  (NS, R)"""
    # p = s*sinh(v) trapezoid; for Re M small the integrand has structures of size |M| cos(arg M)
    pmax = 50.0 / R + 3 * abs(M)
    s = min(abs(M), 1 / R)
    vmax = np.arcsinh(pmax / s)
    v = np.linspace(-vmax, vmax, 2 * n + 1)
    p = s * np.sinh(v)
    jac = s * np.cosh(v) * (v[1] - v[0])
    e = np.exp(-R * omega(p, M))
    ns = -np.sum(jac * np.log1p(e)) / (2 * pi)
    if abs(e).max() < 1:
        rr = -np.sum(jac * np.log1p(-e)) / (2 * pi)
    else:
        rr = np.nan
    return ns, rr


# ---------------------------------------------------------------------------------------------------- Hamiltonian
class Model:
    def __init__(self, Lmax, phase):
        """phase = +1: basis for Re m > 0 (ordered);  -1: Re m < 0 (disordered)"""
        self.phase = phase
        self.Lmax = Lmax
        self.NS = Basis(Lmax, 'NS')
        self.RR = Basis(Lmax, 'Re' if phase > 0 else 'Ro')

    def set(self, M, R, nquad=6000, chunk=400):
        """energies e1 (NS), e2 (R) and v = <NS|int sigma|R> for complex M (Re M > 0) and real R.  Units: M, R arbitrary."""
        M = complex(M)
        self.M, self.R = M, R
        isreal = (M.imag == 0)
        k1 = self.NS.modes2 * pi / R
        k2 = self.RR.modes2 * pi / R
        w1, w2 = omega(k1, M), omega(k2, M)
        kap1, kap2 = kappa(k1, M, R, nquad), kappa(k2, M, R, nquad)
        lS = logS(M, R, nquad)
        c1, c2 = casimir(M, R)
        bulk = R * M * M * np.log(M * M) / (8 * pi)
        self.c1, self.c2, self.bulk = c1, c2, bulk
        O1, O2, O2P = self.NS.occ, self.RR.occ, self.RR.occP
        self.e1 = bulk + c1 + O1 @ w1
        self.e2 = bulk + c2 + O2 @ w2
        # one-particle legs
        a1 = O1 @ (-kap1 - 0.5 * np.log(R * w1))
        a2 = O2 @ (kap2 - 0.5 * np.log(R * w2))

        def pairs(O, p, w):
            T = np.zeros((len(p), len(p)), complex)
            for i in range(len(p)):
                for j in range(len(p)):
                    if i != j:
                        T[i, j] = np.log(abs(p[i] - p[j])) - np.log(w[i] + w[j])
            return 0.5 * np.einsum('ij,ij->i', O @ T, O)
        a1 = a1 + pairs(O1, k1, w1)
        a2 = a2 + pairs(O2, k2, w2)
        pref = lS + np.log(SBAR) + 0.125 * np.log(M) + np.log(R)
        C = np.log(w1[:, None] + w2[None, :]) - np.log(np.abs(k1[:, None] - k2[None, :])) \
            + 1j * pi * (k1[:, None] < k2[None, :])
        n1, n2 = self.NS.dim, self.RR.dim
        V = np.empty((n1, n2), dtype=float if isreal else complex)
        nrm1 = np.where(self.NS.sym, 1 / np.sqrt(2), 1.0)
        nrm2 = np.where(self.RR.sym, 1 / np.sqrt(2), 1.0)
        Z = O1 @ C
        for s in range(0, n1, chunk):
            z = Z[s:s + chunk]
            X = (z.real @ O2.T) + 1j * (z.imag @ O2.T) + a1[s:s + chunk, None] + a2[None, :] + pref
            Y = (z.real @ O2P.T) + 1j * (z.imag @ O2P.T) + a1[s:s + chunk, None] + a2[None, :] + pref
            W = (np.exp(X) + np.exp(Y)) * nrm1[s:s + chunk, None] * nrm2[None, :]
            V[s:s + chunk] = W.real if isreal else W
        self.V = V
        return self

    def dims(self, L):
        return self.NS.dim_at(L), self.RR.dim_at(L)

    def dense(self, h, L=None):
        n1, n2 = self.dims(L if L is not None else self.Lmax)
        V = self.V[:n1, :n2]
        H = np.zeros((n1 + n2, n1 + n2), dtype=np.result_type(V.dtype, type(h), complex if np.iscomplexobj(self.e1) else float))
        H[:n1, n1:] = h * V
        H[n1:, :n1] = h * V.T
        H[np.arange(n1), np.arange(n1)] = self.e1[:n1]
        H[np.arange(n1, n1 + n2), np.arange(n1, n1 + n2)] = self.e2[:n2]
        return H
