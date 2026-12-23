"""Eigenstates of the truncated Hamiltonian (hamiltonian.py) for complex couplings, and extrapolation in the truncation level.

E and <sigma> are obtained from the bilinear Rayleigh quotient v^T H v / v^T v (error quadratic in the residual).
"""
import copy
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')
from math import pi
import sys
from pathlib import Path

import numpy as np
import scipy.linalg as sl

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.yang_lee_edge.field_theory_2d import hamiltonian as T

DEG = pi / 180


def matvec(mod, h, L, x):
    n1, n2 = mod.dims(L)
    V = mod.V[:n1, :n2]
    y = np.empty(n1 + n2, dtype=complex)
    if np.iscomplexobj(V):
        y[:n1] = mod.e1[:n1] * x[:n1] + h * (V @ x[n1:])
        y[n1:] = mod.e2[:n2] * x[n1:] + h * (V.T @ x[:n1])
    else:
        a, b = x[:n1], x[n1:]
        y[:n1] = mod.e1[:n1] * a + h * (V @ b.real + 1j * (V @ b.imag))
        y[n1:] = mod.e2[:n2] * b + h * (V.T @ a.real + 1j * (V.T @ a.imag))
    return y


def sigma_exp(mod, L, x):
    """<sigma> = v^T (dH/dh) v / (R v^T v)"""
    n1, n2 = mod.dims(L)
    V = mod.V[:n1, :n2]
    a, b = x[:n1], x[n1:]
    return 2 * (a @ (V @ b)) / (x @ x) / mod.R


def embed(mod, x, L0, L):
    """vector at truncation L0 -> vector at truncation L (or restriction if L < L0)"""
    a1, a2 = mod.dims(L0)
    n1, n2 = mod.dims(L)
    y = np.zeros(n1 + n2, dtype=complex)
    k1, k2 = min(a1, n1), min(a2, n2)
    y[:k1] = x[:k1]
    y[n1:n1 + k2] = x[a1:a1 + k2]
    return y


def davidson(mod, h, L, x0, L0=10, tol=1e-11, maxit=60, theta0=None, verbose=False):
    """follow the eigenvector closest (in overlap) to x0.  Preconditioner: exact block (level <= L0) + diagonal."""
    n1, n2 = mod.dims(L)
    p1, p2 = mod.dims(min(L0, L))
    idx = np.concatenate([np.arange(p1), n1 + np.arange(p2)])
    H00 = mod.dense(h, min(L0, L)).astype(complex)
    d = np.concatenate([mod.e1[:n1], mod.e2[:n2]]).astype(complex)
    x = np.asarray(x0, complex) / np.linalg.norm(x0)
    Q = [x]
    HQ = [matvec(mod, h, L, x)]
    scale = max(1.0, abs(d[0]))
    ref = x.conj().copy()
    lu, thlu = None, None
    theta = (x @ HQ[0]) / (x @ x)
    for it in range(maxit):
        q = np.array(Q).T
        hq = np.array(HQ).T
        T = q.conj().T @ hq
        w, s = np.linalg.eig(T)
        ov = np.abs((ref @ q) @ s) / np.linalg.norm(s, axis=0)
        j = int(np.argmax(ov))
        v = q @ s[:, j]
        hv = hq @ s[:, j]
        nv = np.linalg.norm(v)
        v, hv = v / nv, hv / nv
        theta = (v @ hv) / (v @ v)
        r = hv - theta * v
        rn = np.linalg.norm(r)
        if verbose:
            print('   it %2d theta %s res %.2e ov %.4f' % (it, np.round(theta, 12), rn, ov[j]))
        if rn < tol * scale:
            break
        ref = v.conj()
        if len(Q) > 24:
            Q, HQ = [v], [hv]
        if lu is None or abs(theta - thlu) > 1e-6 * scale:
            lu = sl.lu_factor(H00 - (theta + 1e-9 * (1 + 1j)) * np.eye(len(idx)))
            thlu = theta
        den = d - theta
        den = np.where(np.abs(den) < 1e-3, 1e-3, den)

        def prec(z):
            y = z / den
            y[idx] = sl.lu_solve(lu, z[idx])
            return y
        kr, kv = prec(r), prec(v)
        t = -kr + (v @ kr) / (v @ kv) * kv
        for _ in range(2):
            for qq in Q:
                t = t - qq * (qq.conj() @ t)
        nt = np.linalg.norm(t)
        if nt < 1e-14:
            break
        t = t / nt
        Q.append(t)
        HQ.append(matvec(mod, h, L, t))
    return theta, v, rn


def nested(mod, h, x0, Lstart, Ls, L0=10, tol=1e-11):
    """energies and <sigma> of the followed state for the list Ls (increasing); x0 lives at truncation Lstart"""
    out = []
    x, Lc = x0, Lstart
    for L in Ls:
        x = embed(mod, x, Lc, L)
        th, x, rn = davidson(mod, h, L, x, L0=L0, tol=tol)
        out.append((th, sigma_exp(mod, L, x), rn))
        Lc = L
    return np.array([o[0] for o in out]), np.array([o[1] for o in out]), max(o[2] for o in out), x


def extrap(Ls, y, nt=5, na=2, shift=0.375, pa=5.75):
    """y(L) = y_oo + sum_{n<nt} c_n x^{-7/4-n} + (-1)^L sum_{j<na} d_j x^{-pa-j},  x = L + shift; weights x^4.
    (sigma x sigma -> 1, eps, ...: levels above the cut contribute with density l^{-7/4-1-n}; the small alternating part is empirical)"""
    Ls = np.asarray(Ls, float)
    x = Ls + shift
    sg = (-1.0)**Ls
    cols = [np.ones_like(x)] + [x**(-1.75 - n) for n in range(nt)] + [sg * x**(-pa - j) for j in range(na)]
    A = np.array(cols).T
    sc = np.abs(A).max(axis=0)
    w = x**4
    c, *_ = np.linalg.lstsq(A / sc * w[:, None], np.asarray(y) * w, rcond=None)
    return c[0]


def extrap_err(Ls, y, variants=((5, 2, 0), (6, 2, 0), (5, 2, 2), (4, 2, 2), (5, 1, 0))):
    """central value = first variant (nt, na, number of low levels dropped); error = largest deviation of the others / 2"""
    Ls = np.asarray(Ls)
    y = np.asarray(y)
    v = []
    for nt, na, d in variants:
        if len(Ls) - d >= nt + na + 1:
            v.append(extrap(Ls[d:], y[d:], nt, na))
    v = np.array(v)
    return v[0], (np.max(np.abs(v - v[0])) / 2 if len(v) > 1 else np.nan)


_models = {}


def model(L, phase):
    if (L, phase) not in _models:
        _models[(L, phase)] = T.Model(L, phase)
    return _models[(L, phase)]


def snapshot(mod):
    """copy that survives the next call of Model.set"""
    return copy.copy(mod)


class Frame:
    """The Hamiltonian at m = e^{i phim}, h = |xi| e^{i(phi + 15 phim/8)} (angles in degrees), circumference r, truncation level L.  The free energy depends on
    xi = h/m^{15/8} = |xi| e^{i phi} only; the frame angle phim is chosen such that the wanted vacuum is the lowest state.

        G(xi) = F e^{-2 i phim} - 2 i phim/(8 pi),    M(xi) = -dG/dxi = -<sigma> e^{-i phim/8}"""

    def __init__(self, phim, r, L):
        self.phim, self.r, self.L = phim, r, L
        self.m = np.exp(1j * phim * DEG)
        ph = 1 if np.cos(phim * DEG) > 0 else -1
        self.ph = ph
        self.mod = snapshot(model(L, ph).set(self.m * ph, r))
        n1, n2 = self.mod.dims(L)
        self.n1, self.n2 = n1, n2
        self.V = self.mod.V[:n1, :n2]
        self.d = np.concatenate([self.mod.e1[:n1], self.mod.e2[:n2]]).astype(complex)

    def h(self, ax, phi):
        return ax * np.exp(1j * (phi + 15 * self.phim / 8) * DEG)

    def inv(self, E, sg):
        a = self.phim * DEG
        return E / self.r * np.exp(-2j * a) - 2j * a / (8 * pi), -sg * np.exp(-1j * a / 8)

    def E_of_G(self, G):
        a = self.phim * DEG
        return (G + 2j * a / (8 * pi)) * np.exp(2j * a) * self.r

    def matrix(self, ax, phi):
        n1 = self.n1
        H = np.zeros((n1 + self.n2,) * 2, complex)
        h = self.h(ax, phi)
        H[:n1, n1:] = h * self.V
        H[n1:, :n1] = h * self.V.T
        H[np.arange(len(self.d)), np.arange(len(self.d))] = self.d
        return H

    def nearest(self, ax, phi, Gpred, nv=6, it=4):
        """eigenpairs nearest to the predicted energy by shift-invert subspace iteration; returns arrays G, M, E, vecs"""
        H = self.matrix(ax, phi)
        s = self.E_of_G(Gpred) + 1e-7 * (1 + 1j)
        lu = sl.lu_factor(H - s * np.eye(len(H)), check_finite=False)
        rng = np.random.default_rng(1)
        X = rng.normal(size=(len(H), nv)) + 1j * rng.normal(size=(len(H), nv))
        for _ in range(it):
            X = sl.lu_solve(lu, X, check_finite=False)
            X, _r = np.linalg.qr(X)
        Y = sl.lu_solve(lu, X, check_finite=False)
        mu, S = np.linalg.eig(X.conj().T @ Y)
        E = s + 1 / mu
        U = X @ S
        o = np.argsort(abs(E - s))
        E, U = E[o], U[:, o]
        nn = np.einsum('ik,ik->k', U, U)
        a, b = U[:self.n1], U[self.n1:]
        sg = 2 * np.einsum('ik,ik->k', a, self.V @ b) / nn / self.r
        G, M = self.inv(E, sg)
        return G, M, E, U / np.sqrt(nn)

    def full(self, ax, phi):
        w, v = np.linalg.eig(self.matrix(ax, phi))
        nn = np.einsum('ik,ik->k', v, v)
        a, b = v[:self.n1], v[self.n1:]
        sg = 2 * np.einsum('ik,ik->k', a, self.V @ b) / nn / self.r
        G, M = self.inv(w, sg)
        return w, G, M, v / np.sqrt(nn)
