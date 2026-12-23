"""Interface tension of the phi^4 theory to two loops: the graphs of graphs.py for a flat wall f = tanh(z/2).

Fluctuations with the transverse momentum k obey -d^2/dz^2 + k^2 + 1 - (3/2)/cosh^2(z/2).  With q = 2 (1 + k^2)^(1/2) and t = tanh(z/2) their Green function is

    g_k(z, z') = exp(-q |z - z'|/2)/q * P_-(t_<) P_+(t_>)/[(q^2 - 1)(q^2 - 4)],        P_+-(t) = 3 t^2 +- 3 q t + q^2 - 1.

In real space G = G_free + psi_0 psi_0' Phi_0(rho) + int_k [g_k - g_k,free - psi_0 psi_0' (1/k^2 - 1/(k^2 + 1))] with the zero mode psi_0, where Phi_0 contains the long waves of the
wall and an arbitrary constant C.  The sum of the graphs must not depend on C.  In units of the bare mass the tension is

    Sigma = (2/3 hbar) [1 + t_1 a + t_2 a^2 + ...],        a = 3 hbar/(8 pi),        t_1 = (3/8)(4 + ln 3),        t_2 = 1.811798.

    python calculations/droplets/two_loop/flat_wall.py              2 min: t_2 for two values of C; mass of the wall in two dimensions; double well in one dimension
"""
import os
import sys
from pathlib import Path

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')                              # the matrices are small
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import j0, k0
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.two_loop.waves import Grid
from calculations.droplets.two_loop.graphs import window, KAPPA_W, KAPPA_3, C3

GE = 0.57721566490153286


def gk(q, z, zp):
    """Green function for q (column) and points z, zp"""
    t1 = np.tanh(np.minimum(z, zp) / 2)
    t2 = np.tanh(np.maximum(z, zp) / 2)
    num = (3 * t1 * t1 - 3 * q * t1 + q * q - 1) * (3 * t2 * t2 + 3 * q * t2 + q * q - 1)
    return np.exp(-q * np.abs(z - zp) / 2) / q * num / ((q * q - 1) * (q * q - 4))


psi0 = lambda z: np.sqrt(3 / 8) / np.cosh(z / 2) ** 2
psi1 = lambda z: np.sqrt(3 / 4) * np.tanh(z / 2) / np.cosh(z / 2)


def Rk(k, z, zp):
    """regular part, UV and IR subtracted, by an explicitly cancelled formula"""
    kap = np.sqrt(1 + k * k)
    q = 2 * kap
    t1 = np.tanh(np.minimum(z, zp) / 2)
    t2 = np.tanh(np.maximum(z, zp) / 2)
    dz = np.abs(z - zp)
    # N(q)/((q^2-1)(q^2-4)) - 1 with N expanded: q^4 + 3 q^3 (t2-t1) + q^2 c2 + 3 q (t2-t1)(...) + c0
    a = t2 - t1
    b = t1 * t2
    c3 = 3 * a
    c2 = 3 * (t1 * t1 + t2 * t2) - 2 - 9 * b
    c1 = 3 * t2 * (3 * t1 * t1 - 1) - 3 * t1 * (3 * t2 * t2 - 1)
    c0 = (3 * t1 * t1 - 1) * (3 * t2 * t2 - 1)
    D = (q * q - 1) * 4 * k * k
    frac = (c3 * q ** 3 + (c2 + 5) * q * q + c1 * q + (c0 - 4)) / D
    pp = psi0(z) * psi0(zp)
    return np.exp(-kap * dz) / (2 * kap) * frac - pp / (k * k * (1 + k * k))


def Gprime_kink(z, zp, lam=2e-3):
    """one dimension: Green function without the zero mode, the finite part for k^2 -> 0"""
    def av(l):
        s = 0
        for x in (l, -l):
            q = 2 * np.sqrt(1 + x)
            s = s + gk(q, z, zp) / 2
        return s
    return (4 * av(lam) - av(2 * lam)) / 3


def tau_solve(src, src_inf, g):
    """z > 0 only: (-d^2 + W) tau = src, src odd with limit src_inf:  tau = psi0 Int_0^z ds psi0^-2 Int_s^inf psi0 src"""
    z = g.r
    Z = g.edges[-1]
    F = g.cumR(psi0(z) * src) + psi0(Z) * src_inf
    return psi0(z) * g.cumL(F / psi0(z) ** 2)


class Sunset:
    def __init__(self, d, C=0.0, Kmax=120.0, cL=60.0, Kmin=14.0, nz=8, Zo=22.0, zl=2.5, n=10, na=12, nkp=10, dz=2.5):
        self.d, self.C, self.Kmax, self.cL, self.Kmin, self.n, self.na, self.nkp, self.dz = d, C, Kmax, cL, Kmin, n, na, nkp, dz
        x, w = leggauss(nz)  # s(z) is even: z > 0 only
        e = np.linspace(0, Zo, int(np.ceil(Zo / zl)) + 1)
        self.zo = (0.5 * (e[1:] + e[:-1])[:, None] + 0.5 * np.diff(e)[:, None] * x).ravel()
        self.wo = (0.5 * np.diff(e)[:, None] * w).ravel()
        self.Zo = Zo
        self.x, self.w = leggauss(n)
        self.xa, self.wa = leggauss(na)
        self.xk, self.wk = leggauss(nkp)
        if d == 3:
            self.e = np.array([0, 0.03, 0.12, 0.35, 0.8, 1.5, 2.6, 4.2, 6.5, 10, 14, 19, 25, 32, 40, 50])
        else:
            self.e = np.array([0, 0.004, 0.02, 0.08, 0.25, 0.7, 1.5, 2.6, 4.2, 6.5, 10, 14, 19, 25, 32, 40, 50])

    def kquad(self, K, rmax):
        dk = min(2.0, 6.0 / max(rmax, 1.0))
        lo = np.concatenate([[0, 0.1, 0.3, 0.6], 0.6 + np.arange(1, int(np.ceil((K - 0.6) / dk)) + 1) * (K - 0.6) / np.ceil((K - 0.6) / dk)]) if dk > 0.3 else np.linspace(0, K, int(np.ceil(K / dk)) + 1)
        k = (0.5 * (lo[1:] + lo[:-1])[:, None] + 0.5 * np.diff(lo)[:, None] * self.xk).ravel()
        w = (0.5 * np.diff(lo)[:, None] * self.wk).ravel()
        return k, w * window(k / K)

    def Phi0(self, r):
        if self.d == 3:
            small = r < 1e-8
            r = np.where(small, 1e-8, r)
            return -(np.log(r) + GE + k0(r)) / (2 * np.pi) + self.C
        return -(r + np.exp(-r)) / 2 + self.C

    def G(self, z, zp, rh, K):
        """full propagator; z scalar"""
        d = self.d
        R = np.sqrt((z - zp) ** 2 + rh ** 2)
        k, w = self.kquad(K, rh.max())
        if d == 3:
            m = (w * k / (2 * np.pi))[:, None] * j0(np.outer(k, rh))
            G0 = np.exp(-R) / (4 * np.pi * R)
        else:
            m = (w / np.pi)[:, None] * np.cos(np.outer(k, rh))
            G0 = k0(R) / (2 * np.pi)
        dG = (m * Rk(k[:, None], np.full_like(zp, z), zp)).sum(0) + psi0(z) * psi0(zp) * self.Phi0(rh)
        return G0, dG

    def inner(self, z):
        d = self.d
        v = 3 * np.tanh(z / 2)
        tot = 0.0
        ms = (lambda r: 2 * np.pi * r) if d == 3 else (lambda r: 2.0 + 0 * r)
        Zm = 16.0
        for i in range(len(self.e) - 1):
            a, b = self.e[i], self.e[i + 1]
            q = 0.5 * (a + b) + 0.5 * (b - a) * self.x
            wq = 0.5 * (b - a) * self.w
            ZP, RH, W = [], [], []
            for qq, ww in zip(q, wq):
                # A: rho = qq, |dz| <= rho
                lo, hi = z - qq, z + qq
                if qq > 8:
                    lo, hi = max(lo, -Zm), min(hi, Zm)
                if hi > lo:
                    n = int(np.ceil((hi - lo) / self.dz))
                    xa, wa = (self.xa, self.wa)
                    e = np.linspace(lo, hi, n + 1)
                    zp = (0.5 * (e[1:] + e[:-1])[:, None] + 0.5 * np.diff(e)[:, None] * xa).ravel()
                    wz = (0.5 * np.diff(e)[:, None] * wa).ravel()
                    ZP.append(zp)
                    RH.append(np.full_like(zp, qq))
                    W.append(ww * wz * ms(qq))
                # B: |dz| = qq, rho <= |dz|
                for sg in (1, -1):
                    if qq > 8 and abs(z + sg * qq) > Zm:
                        continue
                    n = int(np.ceil(qq / self.dz))
                    e = np.linspace(0, qq, n + 1)
                    rh = (0.5 * (e[1:] + e[:-1])[:, None] + 0.5 * np.diff(e)[:, None] * self.xa).ravel()
                    wr = (0.5 * np.diff(e)[:, None] * self.wa).ravel()
                    ZP.append(np.full_like(rh, z + sg * qq))
                    RH.append(rh)
                    W.append(ww * wr * ms(rh))
            if not ZP:
                continue
            ZP, RH, W = map(np.concatenate, (ZP, RH, W))
            K = min(self.Kmax, max(self.Kmin, self.cL / max(a, 1e-9)))
            G0, dG = self.G(z, ZP, RH, K)
            G = G0 + dG
            vp = 3 * np.tanh(ZP / 2)
            tot += W @ (v * vp * G ** 3 - v * v * G0 ** 3)
        dW = -1.5 / np.cosh(z / 2) ** 2
        tail = 0.0
        if d == 3:
            Dz = -1 / (4 * np.pi) + np.log(3) / (4 * np.pi) * psi1(z) ** 2 + self.C * psi0(z) ** 2
            tail = -(v * v * dW / (8 * np.pi ** 2)) * KAPPA_W / self.Kmax ** 2 - 9 / (16 * np.pi) * v * v * dW * Dz * KAPPA_3 / self.Kmax ** 3
        I3 = 0.0 if d == 3 else C3 / (4 * np.pi ** 2)
        return tot + tail + (v * v - 9) * I3

    def run(self):
        return 2 * (self.wo @ np.array([self.inner(z) for z in self.zo])) / 12


def I_b2():
    """Int dk/(2 pi) 1/(2 kappa (k^2+3/4)), d = 2"""
    from scipy.integrate import quad
    return quad(lambda k: 1 / (2 * np.pi) / (np.sqrt(1 + k * k) * (k * k + 0.75)), 0, np.inf, epsabs=1e-14, epsrel=1e-13)[0]


def local(d, C=0.0, g=None):
    """figure-eight and dumbbell per area, twice the half line; D(z) = G(x, x)"""
    g = g or Grid(np.linspace(0, 34, 23), 16)
    z = g.r
    if d == 3:
        Dinf = -1 / (4 * np.pi)
        D = Dinf + np.log(3) / (4 * np.pi) * psi1(z) ** 2 + C * psi0(z) ** 2
    elif d == 2:
        Dinf = 0.0
        D = I_b2() * psi1(z) ** 2 + (C - 1 / np.pi) * psi0(z) ** 2
    else:
        Dinf = 0.5
        D = Gprime_kink(z, z)
    x8 = -(3 / 8) * 2 * g.quad(D * D - Dinf ** 2)
    f = np.tanh(z / 2)
    src = 3 * f * D
    tau = tau_solve(src, 3 * Dinf, g)
    xd = 2 * g.quad(src * tau - 9 * Dinf ** 2) / 8
    out = dict(x8=x8, xd=xd, D=D, g=g, tau=tau)
    if d == 1:
        S = 2 / 3
        out['j2'] = -(1 / (4 * S)) * 2 * g.quad(z * (1 - f * f) / 2 * src)       # G f'' = -(1/2) z f'
    return out


def sunset_kink(Z=26.0, n=12, dl=1.0):
    """sunset of the double well in one dimension"""
    x, w = leggauss(n)
    tot = 0.0
    e = np.linspace(-Z, Z, int(round(2 * Z / dl)) + 1)
    X = (0.5 * (e[1:] + e[:-1])[:, None] + 0.5 * np.diff(e)[:, None] * x).ravel()
    Wx = (0.5 * np.diff(e)[:, None] * w).ravel()
    er = np.arange(0, 45.01, 1.0)
    R = (0.5 * (er[1:] + er[:-1])[:, None] + 0.5 * np.diff(er)[:, None] * x).ravel()
    Wr = (0.5 * np.diff(er)[:, None] * w).ravel()
    for a, wa in zip(X, Wx):
        for sg in (1, -1):
            b = a + sg * R
            G = Gprime_kink(np.full_like(b, a), b)
            G0 = np.exp(-R) / 2
            tot += wa * (Wr @ (9 * np.tanh(a / 2) * np.tanh(b / 2) * G ** 3 - 9 * G0 ** 3))
    return tot / 12


def double_well():
    """two-loop coefficient for the tunneling path of the double well; exact: -71/48"""
    out = local(1)
    return out['x8'] + out['xd'] + sunset_kink() + out['j2']


def tension(d, C=0.0, **options):
    """second-order term of Sigma in powers of hbar"""
    out = local(d, C)
    return -(out['x8'] + out['xd'] + Sunset(d, C, **options).run())


if __name__ == '__main__':
    print('one dimension, double well: %.10f, exact -71/48 = %.10f' % (double_well(), -71 / 48))
    print('two dimensions: Sigma_2 = %.7f;  J. Evslin, arXiv:2104.07991: 0.0063165(25)' % tension(2))
    for C in (0.0, 0.4):
        print('three dimensions, C = %.1f: t_2 = %.7f' % (C, 32 * np.pi**2 / 3 * tension(3, C)), flush=True)
