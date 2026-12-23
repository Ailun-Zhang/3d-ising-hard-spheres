"""One-loop determinant of the critical droplet of phi^4 theory in d = 3 (units: mass m = 1 of the stable phase at zero field).

f = phi/v solves  f'' + 2 f'/r = f (f^2 - 1)/2 - eta,  eps = 3 eta = 2/R.  Fluctuation operator M = -Laplace + (3 f^2 - 1)/2.  The program computes

    ln |det' M / det M_0|     (three translations removed, dimensional regularization)

from partial waves: Gelfand-Yaglom equations for each l, the first Born term exactly, the second-order term of the uniform expansion summed over all l,
and an extrapolation of the rest in l.

    python calculations/droplets/one_loop/determinant.py 10 20 40       determinants for these radii (30 s each) -> build/one_loop/determinants.jsonl
    python calculations/droplets/one_loop/determinant.py --check        weak potential against second-order perturbation theory; accuracy of the profile
"""
import json
import sys
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import solve_ivp


def cheb(N):
    x = np.cos(np.pi * np.arange(N + 1) / N)
    c = np.ones(N + 1); c[0] = c[-1] = 2.0
    c = c * (-1.0) ** np.arange(N + 1)
    X = np.tile(x, (N + 1, 1)).T
    dX = X - X.T
    D = np.outer(c, 1.0 / c) / (dX + np.eye(N + 1))
    D -= np.diag(D.sum(axis=1))
    return D, x


class Profile:
    """Exact critical droplet by Chebyshev collocation + Newton on [a,b]."""

    def __init__(self, R0, Lw=28.0, N=360, verbose=False):
        """R0 = radius where f=0 (constraint); eta (hence eps=3 eta) is solved for."""
        eta = 2.0 / (3.0 * R0)
        a = max(R0 - Lw, 0.0); b = R0 + Lw
        self.a, self.b, self.N, self.R0 = a, b, N, R0
        D, x = cheb(N)
        self.x = x
        r = 0.5 * (a + b) + 0.5 * (b - a) * x      # r[0]=b, r[N]=a
        self.r = r
        D1 = D * (2.0 / (b - a)); D2 = D1 @ D1
        self.D1 = D1
        w = np.ones(N + 1); w[0] = w[-1] = 0.5
        self.bw = w * (-1.0) ** np.arange(N + 1)
        x0 = (2 * R0 - a - b) / (b - a)
        t = self.bw / (x0 - x)
        crow = t / t.sum()
        f = -np.tanh((r - R0) / 2.0) + eta
        rs = r.copy(); rs[rs == 0] = 1.0
        for it in range(80):
            rts = np.sort(np.roots([0.5, 0.0, -0.5, -eta]).real)
            fm, fp = rts[0], rts[2]
            m2 = (3 * fm ** 2 - 1) / 2; m2p = (3 * fp ** 2 - 1) / 2
            mm, mp = np.sqrt(m2), np.sqrt(m2p)
            F = np.zeros(N + 2); J = np.zeros((N + 2, N + 2))
            F[:N + 1] = D2 @ f + (2.0 / rs) * (D1 @ f) - 0.5 * f * (f * f - 1) + eta
            J[:N + 1, :N + 1] = D2 + np.diag(2.0 / rs) @ D1 - np.diag(0.5 * (3 * f * f - 1))
            J[:N + 1, N + 1] = 1.0
            kb = mm + 1.0 / b
            J[0, :] = 0; J[0, :N + 1] = D1[0, :]; J[0, 0] += kb; J[0, N + 1] = -kb / m2
            F[0] = D1[0, :] @ f + kb * (f[0] - fm)
            J[N, :] = 0; J[N, :N + 1] = D1[N, :]
            if a > 0:
                ka = mp / np.tanh(mp * a) - 1.0 / a
                J[N, N] -= ka; J[N, N + 1] = ka / m2p
                F[N] = D1[N, :] @ f - ka * (f[N] - fp)
            else:
                F[N] = D1[N, :] @ f
            J[N + 1, :N + 1] = crow
            F[N + 1] = crow @ f
            d = np.linalg.solve(J, -F)
            f = f + d[:N + 1]; eta = eta + d[N + 1]
            if verbose:
                print(it, np.abs(d).max(), eta)
            if np.abs(d).max() < 3e-13:
                break
        self.newton_last = np.abs(d).max(); self.newton_it = it
        rts = np.sort(np.roots([0.5, 0.0, -0.5, -eta]).real)
        self.fm, self.fp = rts[0], rts[2]
        self.m2 = (3 * self.fm ** 2 - 1) / 2
        self.m2p = (3 * self.fp ** 2 - 1) / 2
        self.eta = eta; self.eps = 3 * eta; self.Rtw = 2.0 / self.eps
        self.f = f
        self.fpr = D1 @ f
        self.dWin = self.m2p - self.m2
        self.xg, self.wg = leggauss(700)

    # ---- interpolation
    def _interp(self, vals, r):
        r = np.atleast_1d(np.asarray(r, float))
        xx = (2 * r - self.a - self.b) / (self.b - self.a)
        d = xx[:, None] - self.x[None, :]
        hit = d == 0
        d[hit] = 1.0
        t = self.bw / d
        out = (t @ vals) / t.sum(axis=1)
        if hit.any():
            i, j = np.nonzero(hit)
            out[i] = vals[j]
        return out

    def fv(self, r):
        r = np.atleast_1d(np.asarray(r, float))
        out = np.empty_like(r)
        lo = r < self.a; hi = r > self.b; mid = ~(lo | hi)
        out[lo] = self.fp; out[hi] = self.fm
        if mid.any():
            out[mid] = self._interp(self.f, r[mid])
        return out

    def dWv(self, r):
        f = self.fv(r)
        return 1.5 * f * f - 0.5 - self.m2

    def dW(self, r):
        if r < self.a:
            return self.dWin
        if r > self.b:
            return 0.0
        xx = (2 * r - self.a - self.b) / (self.b - self.a)
        d = xx - self.x
        k = np.argmin(np.abs(d))
        if d[k] == 0.0:
            f = self.f[k]
        else:
            t = self.bw / d
            f = (t @ self.f) / t.sum()
        return 1.5 * f * f - 0.5 - self.m2

    def quad_ab(self, fun):
        """Gauss-Legendre integral of fun(r) over [a,b]."""
        r = 0.5 * (self.a + self.b) + 0.5 * (self.b - self.a) * self.xg
        return 0.5 * (self.b - self.a) * (self.wg @ fun(r))

    def action(self):
        """S_hat two ways: (4pi/3) Int r^2 f'^2 (virial) and direct."""
        fpv = lambda r: self._interp(self.fpr, r)
        Sv = 4 * np.pi / 3 * self.quad_ab(lambda r: r ** 2 * fpv(r) ** 2)
        U = lambda f: 0.125 * (f * f - 1) ** 2 - self.eta * f
        Um = U(self.fm)
        Sd = 4 * np.pi * self.quad_ab(lambda r: r ** 2 * (0.5 * fpv(r) ** 2 + U(self.fv(r)) - Um))
        Sd += 4 * np.pi / 3 * self.a ** 3 * (U(self.fp) - Um)
        return Sv, Sd

    def radius(self):
        """zero of f"""
        from scipy.optimize import brentq
        return brentq(lambda r: self.fv(r)[0], max(self.a, 1e-6) , self.b)


# ---------------------------------------------------------------- determinant
def partial_waves(dW, m2, dW0, b, Lmax, r0=0.01, rtol=1e-11, lam1=(0.0,)):
    """Returns dict with E_l = ln ratio_l - Born_l and S1_l = Born_l for l=2..Lmax,
    and for l=0,1: T(b), dT/dlambda(b), Born.  dW: scalar function."""
    l = np.arange(2, Lmax + 1, dtype=float)
    n = l.size
    ll1 = l * (l + 1)
    y0 = (l + 1) / r0 + m2 * r0 / (2 * l + 3)
    D = dW0 * r0 / (2 * l + 3)
    Y0 = np.concatenate([y0, D, D, np.zeros(n), dW0 * r0 ** 2 / (2 * (2 * l + 3))])
    atol = np.concatenate([np.full(n, 1e-10), np.full(2 * n, 1e-14), np.full(n, 1e-15), np.full(n, 1e-14)])

    def rhs(r, Y):
        dw = dW(r)
        y0 = Y[:n]; D = Y[n:2 * n]; D1 = Y[2 * n:3 * n]
        return np.concatenate([ll1 / r ** 2 + m2 - y0 * y0, dw - D * D - 2 * y0 * D,
                               dw - 2 * y0 * D1, D - D1, D1])

    with np.errstate(over='ignore', invalid='ignore'):                      # a too large first trial step overflows and is rejected
        sol = solve_ivp(rhs, (r0, b), Y0, method='DOP853', rtol=rtol, atol=atol)
    assert sol.success
    Yb = sol.y[:, -1]
    out = {'l': l, 'E': Yb[3 * n:4 * n], 'S1': Yb[4 * n:], 'nstep': sol.t.size}

    # l = 0, 1 : linear ODE for T = u/u0, plus lambda-derivative, plus Born
    low = {}
    for ll in (0, 1):
        for lam in (lam1 if ll == 1 else (0.0,)):
            c = 2 * ll + 3
            Y0 = np.array([(ll + 1) / r0 + m2 * r0 / c,
                           1 + (dW0 + lam) * r0 ** 2 / (2 * c), (dW0 + lam) * r0 / c,
                           r0 ** 2 / (2 * c), r0 / c,
                           dW0 * r0 / c, dW0 * r0 ** 2 / (2 * c)])

            def rhs2(r, Y, ll=ll, lam=lam):
                dw = dW(r)
                y0, T, P, Td, Pd, D1, S1 = Y
                return [ll * (ll + 1) / r ** 2 + m2 - y0 * y0, P, (dw + lam) * T - 2 * y0 * P,
                        Pd, (dw + lam) * Td + T - 2 * y0 * Pd, dw - 2 * y0 * D1, D1]

            s2 = solve_ivp(rhs2, (r0, b), Y0, method='DOP853', rtol=1e-12, atol=1e-16)
            assert s2.success
            low[(ll, lam)] = dict(T=s2.y[1, -1], Td=s2.y[3, -1], S1=s2.y[6, -1])
    out['low'] = low
    return out


def A2_terms(p_dW2_quad, a, dWin, m2, nu):
    """Uniform 2nd-order asymptotic term A2_l = -(1/(8 nu^3)) Int r^3 dW^2 (1+(m r/nu)^2)^(-3/2) dr.
    p_dW2_quad = (r_nodes, weights*dW^2) on [a,b]."""
    rq, wq = p_dW2_quad
    c2 = m2 / nu ** 2
    core = (rq[None, :] ** 3 * (1 + c2[:, None] * rq[None, :] ** 2) ** -1.5) @ wq
    if a > 0:
        s = np.sqrt(1 + c2 * a * a)
        inner = dWin ** 2 * a ** 4 / ((s + 1) ** 2 * s)
        core = core + inner
    return -core / (8 * nu ** 3)


def Fsum(x, Nc=4000):
    """F(x) = sum_{l>=0} nu/(nu^2+x^2)^(3/2), nu=l+1/2."""
    x = np.atleast_1d(x)
    nu = np.arange(Nc) + 0.5
    s = (nu[None, :] / (nu[None, :] ** 2 + x[:, None] ** 2) ** 1.5).sum(axis=1)
    g1 = lambda v: (x * x - 2 * v * v) / (v * v + x * x) ** 2.5   # g'(v)
    return s + 1.0 / np.sqrt(Nc ** 2 + x ** 2) + g1(float(Nc)) / 24.0


def lndet(p, Lmax=None, verbose=True, windows=None):
    """Full ln|det'(M)/det(M0)| in dim reg for Profile p.  Returns dict."""
    R = p.Rtw
    if Lmax is None:
        Lmax = int(12 * (R + 6))
    lam = 1e-3
    pw = partial_waves(p.dW, p.m2, p.dW(0.0) if p.a == 0 else p.dWin, p.b, Lmax,
                       lam1=(0.0, lam, -lam, 2 * lam, -2 * lam))
    # quadrature for dW^2 on [a,b]
    rq = 0.5 * (p.a + p.b) + 0.5 * (p.b - p.a) * p.xg
    wq = 0.5 * (p.b - p.a) * p.wg
    dWq = p.dWv(rq)
    quad = (rq, wq * dWq ** 2)
    lall = np.arange(0, Lmax + 1, dtype=float)
    A2 = A2_terms(quad, p.a, p.dWin, p.m2, lall + 0.5)
    # first order, dim reg: -m_- Int r^2 dW dr
    mm = np.sqrt(p.m2)
    first = -mm * (wq @ (rq ** 2 * dWq) + p.dWin * p.a ** 3 / 3.0)
    # total sum of (2l+1) A2_l over all l
    A2tot = -0.25 * (wq @ (rq ** 3 * dWq ** 2 * Fsum(mm * rq)))
    if p.a > 0:
        xi, wi = leggauss(400)
        ri = 0.5 * p.a * (xi + 1); wi2 = 0.5 * p.a * wi
        A2tot += -0.25 * p.dWin ** 2 * (wi2 @ (ri ** 3 * Fsum(mm * ri)))
    low = pw['low']
    T0 = low[(0, 0.0)]
    T1 = low[(1, 0.0)]
    # zero mode: (a) derivative ODE, (b) finite differences in lambda
    Td_a = T1['Td']
    d1 = (low[(1, lam)]['T'] - low[(1, -lam)]['T']) / (2 * lam)
    d2 = (low[(1, 2 * lam)]['T'] - low[(1, -2 * lam)]['T']) / (4 * lam)
    Td_b = (4 * d1 - d2) / 3
    terms = np.empty(Lmax + 1)
    terms[0] = np.log(abs(T0['T'])) - T0['S1'] - A2[0]
    terms[1] = 3 * (np.log(abs(Td_a)) - T1['S1'] - A2[1])
    terms[2:] = (2 * pw['l'] + 1) * (pw['E'] - A2[2:])
    P = np.cumsum(terms)
    res = dict(eps=p.eps, Lmax=Lmax, first=first, A2tot=A2tot, T0=T0['T'], T1=T1['T'], Td_a=Td_a, Td_b=Td_b,
               nstep=pw['nstep'])
    # extrapolate P(L) -> P(inf): P(L) = P_inf + c3/x^3 + c5/x^5 (+c7/x^7), x = L+1
    if windows is None:
        windows = [(0.4, 0.7), (0.5, 1.0), (0.7, 1.0)]
    ext = []
    for (lo, hi) in windows:
        Ls = np.arange(int(lo * Lmax), int(hi * Lmax) + 1)
        x = Ls + 1.0
        for nterm in (2, 3):
            Amat = np.stack([np.ones_like(x)] + [x ** -(3 + 2 * k) for k in range(nterm)], axis=1)
            coef = np.linalg.lstsq(Amat, P[Ls], rcond=None)[0]
            ext.append(coef[0])
    res['Pext'] = ext
    res['Praw'] = P[-1]
    Pinf = ext[3]   # window (0.5,1.0), 3 terms
    res['Pinf'] = Pinf
    res['Perr'] = max(abs(np.array(ext) - Pinf))
    res['lndet'] = first + A2tot + Pinf
    # same with zero-mode way (b)
    res['zm_diff'] = 3 * (np.log(abs(Td_b)) - np.log(abs(Td_a)))
    res['terms_tail'] = terms[-3:]
    return res


def check():
    """(1) Born term against Int r dW I_nu K_nu;  (2) weak potential against second-order perturbation theory in momentum space,
    -(1/2) Int d^3p/(2 pi)^3 |dW~(p)|^2 arctan(p/2)/(4 pi p);  (3) virial theorem and independence of the grid for the droplet"""
    from scipy.integrate import quad
    from scipy.special import ive, kve
    strength, b, Lmax = 0.02, 12.0, 120
    dW = lambda r: strength * np.exp(-(r - 3.0) ** 2)
    pw = partial_waves(dW, 1.0, dW(0.0), b, Lmax)
    for l in (2, 5, 20):
        exact = quad(lambda r: r * dW(r) * ive(l + 0.5, r) * kve(l + 0.5, r), 0, b, epsabs=1e-15, epsrel=1e-13)[0]
        print('Born term, l = %2d: relative difference %.1e' % (l, pw['S1'][l - 2] / exact - 1))
    xg, wg = leggauss(400)
    rq, wq = 0.5 * b * (xg + 1), 0.5 * b * wg
    A2 = A2_terms((rq, wq * dW(rq) ** 2), 0.0, 0.0, 1.0, np.arange(0, Lmax + 1.0) + 0.5)
    low = pw['low']
    terms = np.empty(Lmax + 1)
    for l in (0, 1):
        terms[l] = (2 * l + 1) * (np.log(low[(l, 0.0)]['T']) - low[(l, 0.0)]['S1'] - A2[l])
    terms[2:] = (2 * pw['l'] + 1) * (pw['E'] - A2[2:])
    total = terms.sum() - 0.25 * (wq @ (rq ** 3 * dW(rq) ** 2 * Fsum(rq)))
    fourier = lambda p: 4 * np.pi * (wq @ (rq ** 2 * dW(rq) * np.sinc(p * rq / np.pi)))
    second = -0.5 / (2 * np.pi ** 2) * quad(lambda p: p * fourier(p) ** 2 * np.arctan(p / 2) / (4 * np.pi), 0, 40, limit=400, epsabs=1e-16, epsrel=1e-11)[0]
    print('weak potential of strength %.2f: determinant/second-order perturbation theory = %.4f (1 + O(strength))' % (strength, total / second))
    for R0 in (40.0, 10.0, 4.0):
        a, c = Profile(R0, N=300), Profile(R0, N=360)
        print('droplet of radius %4.1f: virial/direct action - 1 = %.1e, two grids %.1e' % (R0, a.action()[0] / a.action()[1] - 1, a.action()[0] / c.action()[0] - 1))


def determinant(R0, width=28.0, points=360, waves=12):
    p = Profile(R0, Lw=width, N=points)
    Sv, Sd = p.action()
    r = lndet(p, Lmax=int(waves * (p.Rtw + 6)))
    return dict(R0=R0, eps=float(p.eps), lndet=float(r['lndet']), Perr=float(r['Perr']), Sv=float(Sv), Sd=float(Sd), Stw=float(4 * np.pi / 3 * (2.0 / 3) * (2 / p.eps) ** 2),
                Lmax=r['Lmax'], zm_diff=float(r['zm_diff']))


if __name__ == '__main__':
    if '--check' in sys.argv:
        check()
    else:
        sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
        from critical_droplets.solver.inputs import output
        with open(output('one_loop/determinants.jsonl'), 'w', newline='\n') as f:
            for R0 in map(float, sys.argv[1:] or ('10', '20')):
                r = determinant(R0)
                f.write(json.dumps(r) + '\n')
                print('R0 = %.1f: eps = %.6f, ln|det\'/det_0| = %.7f (extrapolation error %.0e)' % (R0, r['eps'], r['lndet'], r['Perr']), flush=True)
