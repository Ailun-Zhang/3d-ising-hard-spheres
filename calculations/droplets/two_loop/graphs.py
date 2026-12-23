"""Two-loop graphs for the weight of a critical droplet.

The weight is (S/2 pi hbar)^(d/2) |det'|^(-1/2) exp(-S/hbar) [1 + hbar X + ...].  With the propagator G of the waves on the droplet (waves.py), V_3 = 3 f, V_4 = 3, and a profile f(r)

    X = - (3/8) int G(x,x)^2                                                                  figure-eight
        + (1/8) int int V_3(x) G(x,x) G(x,y) G(y,y) V_3(y)                                    dumbbell
        + (1/12) int int V_3(x) V_3(y) G(x,y)^3                                               sunset
        + (1/2S^2) int int G(x,y) [Lf(x) Lf(y) - d_i d_j f(x) d_i d_j f(y)]                   translations, L: Laplace operator
        + (1/2S) int int Lf(x) G(x,y) V_3(y) G(y,y)
        - the same graphs in the metastable phase.

The only divergence in three dimensions is the logarithm of the sunset.  It is removed with int d^3x G_M^3 = -ln(M)/(16 pi^2) for the homogeneous phase with the mass M.

The sunset is a double integral.  In polar coordinates around x the propagator is free of singularities after its value for a constant mass has been subtracted; the sum over l is
done at each point.  The translation graphs contain G L f = -(r/2) f', which is exact.  This module is used by weight.py; it prints nothing.
"""
import sys
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import k0
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.two_loop.waves import num

C3 = 0.58597680967236472265          # int_0^oo x K_0(x)^3 dx


def G_hom0(d, M):
    """G(x, x) in a homogeneous phase of mass M"""
    return {1: 1 / (2 * M), 2: -np.log(M) / (2 * np.pi), 3: -M / (4 * np.pi)}[d]


def I3_hom(d, M):
    """int d^dx G^3 in a homogeneous phase of mass M"""
    return {1: 1 / (12 * M ** 4), 2: C3 / (4 * np.pi ** 2 * M ** 2), 3: -np.log(M) / (16 * np.pi ** 2)}[d]


def G_free(d, M, rho):
    if d == 1:
        return np.exp(-M * rho) / (2 * M)
    if d == 2:
        return k0(M * rho) / (2 * np.pi)
    return np.exp(-M * rho) / (4 * np.pi * rho)


def p2_hom(bg, f, M):
    """figure-eight, dumbbell, and sunset per volume in the homogeneous phase f"""
    d = bg.d
    D = G_hom0(d, M)
    v3 = num(bg.V3fun(f))
    v4 = num(bg.V4fun(f))
    return np.array([-v4 / 8 * D * D, v3 * v3 * D * D / (8 * M * M), v3 * v3 * I3_hom(d, M) / 12])


def window(x):
    """smooth cutoff: 1 for x <= 1/2, 0 for x >= 1"""
    s = np.clip((x - 0.5) / 0.5, 1e-9, 1 - 1e-9)
    e = np.clip(1 / (1 - s) - 1 / s, -700, 700)
    w = 1 / (1 + np.exp(e))
    return np.where(x <= 0.5, 1.0, np.where(x >= 1, 0.0, w))


_xq, _wq = leggauss(400)
_x = 0.75 + 0.25 * _xq
KAPPA_W = 0.25 * (_wq @ ((1 - window(_x)) / _x ** 3)) + 0.5     # Int_0^inf (1-w(x))/x^3 dx
KAPPA_3 = 0.25 * (_wq @ ((1 - window(_x)) / _x ** 4)) + 1 / 3.0  # Int_0^inf (1-w(x))/x^4 dx


def local_graphs(wv, D):
    """figure-eight, dumbbell and translation graphs"""
    bg, g, d = wv.bg, wv.g, wv.bg.d
    r = g.r
    Om = bg.Om
    rd = r ** (d - 1)
    a, b = g.edges[0], g.edges[-1]
    Dm = G_hom0(d, bg.M)
    hout = p2_hom(bg, bg.f_out, bg.M)
    x8 = Om * g.quad(rd * (-(bg.V4 / 8) * D * D - hout[0]))
    # tau = int G(x,y) V_3(y) G(y,y)
    src = bg.V3 * D
    U = wv.eAT[0]
    with np.errstate(all='ignore'):
        V = wv.eBS[0] * (r ** (-wv.beta[0]) if d > 1 else 1.0)
        gV = rd * V * src
    w0 = wv.w[0]
    if r[0, 0] == 0 and d > 1:
        gV[0, 0] = 0.0
    IA = 0.0
    if a > 0:
        Up = wv.eA[0, 0, 0] * (wv.at1[0, 0, 0] * wv.T[0, 0, 0] + wv.Tp[0, 0, 0])
        vin = num(bg.V3fun(bg.f_in)) * G_hom0(d, np.sqrt(bg.Mi2))
        IA = vin * a ** (d - 1) * Up / bg.Mi2
    Vp = V[-1, -1] * (-wv.beta[0] / b + wv.bt1[0, -1, -1] + wv.Sp[0, -1, -1] / wv.S_[0, -1, -1])
    IB = -num(bg.V3fun(bg.f_out)) * Dm * b ** (d - 1) * Vp / bg.M2
    CL = g.cumL(rd * U * src) + IA
    CR = g.cumR(gV) + IB
    with np.errstate(all='ignore'):
        tau = (V * CL + U * CR) / w0
    if r[0, 0] == 0 and d > 1:
        tau[0, 0] = U[0, 0] * CR[0, 0] / w0
    xd = Om * g.quad(rd * (src * tau / 8 - hout[1]))
    # translations
    S = bg.S
    j2 = -Om / (4 * S) * g.quad(rd * r * bg.fp * src)
    j1 = 0.0
    if d > 1:
        U2 = r ** 2 * wv.eAT[2]
        with np.errstate(all='ignore'):
            V2 = wv.eBS[2] * r ** (-wv.beta[2])
            gv = rd * V2 * bg.hh
        if r[0, 0] == 0:
            gv[0, 0] = 0.0
        q = g.cumL(rd * U2 * bg.hh)
        hGh = 2 * g.quad(gv * q) / wv.w[2]
        j1 = -(d - 1) * (d - 2) / (8 * S) - (d - 1) / d * Om / (2 * S * S) * hGh
    # interior
    if a > 0:
        vol = Om / d * a ** d
        hin = p2_hom(bg, bg.f_in, np.sqrt(bg.Mi2))
        x8 += vol * (hin[0] - hout[0])
        xd += vol * (hin[1] - hout[1])
    return dict(x8=x8, xd=xd, j1=j1, j2=j2, tau=tau)


class Sunset:
    def __init__(self, wv, n_ang=16, n_rho=10, n_rp=10, dr=2.5, Lout=20.0, Lc=14.0, n_out=8, out_len=2.5, cL=60.0, Lmin=None, graded=True):
        self.wv, self.bg, self.g = wv, wv.bg, wv.g
        self.n_ang, self.n_rho, self.n_rp, self.dr, self.Lc, self.cL = n_ang, n_rho, n_rp, dr, Lc, cL
        bg = self.bg
        d = bg.d
        self.Lmin = Lmin if Lmin is not None else int(5 * bg.Rr + 60)
        self.D = None
        lo = max(0.0, bg.Rr - Lout)
        hi = min(bg.Rr + Lout, self.g.edges[-1] - 11.0)
        n = max(1, int(np.ceil((hi - lo) / out_len)))
        e = np.linspace(lo, hi, n + 1)
        x, w = leggauss(n_out)
        self.ro = (0.5 * (e[1:] + e[:-1])[:, None] + 0.5 * np.diff(e)[:, None] * x).ravel()
        self.wo = (0.5 * np.diff(e)[:, None] * w).ravel()
        self.lo = lo
        self.hi = hi
        if d == 1:
            self.rho_e = np.arange(0, 60.01, 1.5)
        elif d == 2:
            self.rho_e = np.array([0, 0.004, 0.02, 0.08, 0.25, 0.7, 1.5, 2.6, 4.2, 6.5, 10, 15, 22, 32, 46, 66, 95, 136, 200, 300, 450])
        else:
            self.rho_e = np.array([0, 0.03, 0.12, 0.35, 0.8, 1.5, 2.6, 4.2, 6.5, 10, 15, 22, 32, 46, 66, 95, 136, 200, 300, 450])
        self.xg, self.wg = leggauss(n_rho)
        self.xa, self.wa = leggauss(n_ang)
        self.xp, self.wp = leggauss(n_rp)
        dg = wv.deg / bg.Om
        self.degO = dg.copy()
        if d > 1:
            l = wv.l
            if d == 3:
                self.ra = (2 * l + 1) / (l + 1)
                self.rb = l / (l + 1)

    def rho_edges(self, r, rmax):
        """radial panels around x: graded at small rho, geometric at large rho, fine again where the sphere of radius rho leaves the wall (rho near r + R0)"""
        if self.bg.d == 1:
            return self.rho_e
        b = self.rho_e
        q = r + self.bg.Rr - self.Lc
        if q <= 8.0:
            lo = b[b <= 6.5]
            st = 6.5
        else:
            lo = b[b < q - 0.7]
            st = q
            lo = np.append(lo, q)
        n = max(1, int(np.ceil((rmax - st) / self.dr)))
        return np.concatenate([lo, np.linspace(st, rmax, n + 1)[1:]])

    def points(self, r, rho):
        """angular points for |x| = r, |y-x| = rho: r', cos, weight (including the measure of d^dy at fixed rho)"""
        d = self.bg.d
        if d == 1:
            rp = np.array([abs(r + rho), abs(r - rho)])
            c = np.array([1.0, np.sign(r - rho) if r != rho else 1.0])
            return rp, c, np.ones(2)
        R0 = self.bg.Rr
        a, b = abs(r - rho), r + rho
        if rho > 8.0:
            a = max(a, R0 - self.Lc)
            b = min(b, R0 + self.Lc)
            if b <= a:
                return None
        if d == 3:
            if rho <= 1.5:
                rp = np.sqrt(r * r + rho * rho + 2 * r * rho * self.xa)
                return rp, (r + rho * self.xa) / rp, 2 * np.pi * rho ** 2 * self.wa
            n = int(np.ceil((b - a) / self.dr))
            e = np.linspace(a, b, n + 1)
            rp = (0.5 * (e[1:] + e[:-1])[:, None] + 0.5 * np.diff(e)[:, None] * self.xp).ravel()
            w = (0.5 * np.diff(e)[:, None] * self.wp).ravel()
            c = np.clip((r * r + rp * rp - rho * rho) / (2 * r * rp), -1, 1)
            return rp, c, 2 * np.pi * rho * rp / r * w
        # d = 2
        if rho <= 1.5:
            n = self.n_ang + 8
            th = (np.arange(n) + 0.5) * np.pi / n
            w = np.full(n, np.pi / n)
        else:
            n = int(np.ceil((b - a) / self.dr))
            e = np.linspace(a, b, n + 1)
            te = np.arccos(np.clip((e * e - r * r - rho * rho) / (2 * r * rho), -1, 1))[::-1]
            th = (0.5 * (te[1:] + te[:-1])[:, None] + 0.5 * np.diff(te)[:, None] * self.xp).ravel()
            w = (0.5 * np.diff(te)[:, None] * self.wp).ravel()
        rp = np.sqrt(np.maximum(r * r + rho * rho + 2 * r * rho * np.cos(th), 0))
        c = np.clip((r + rho * np.cos(th)) / np.where(rp > 0, rp, 1), -1, 1)
        return rp, c, 2 * rho * w

    def row(self, r):
        """interpolation of all waves at the outer point"""
        wv, g, d = self.wv, self.g, self.bg.d
        k = int(g.locate(np.array([r]))[0])
        m = g.P.interp(np.array([(r - g.mid[k]) / g.h[k]]))[0]
        o = dict(r=r, k=k)
        for n in ('eAT', 'eA', 'eBS', 'eB'):
            o[n] = getattr(wv, n)[:, k, :] @ m
        for n in ('psi', 'pz', 'qz'):
            o[n] = getattr(wv, n)[k] @ m
        if d > 1:
            o['pz'] = o['pz'] * r ** (-wv.beta[1])
        return o

    def deltaG(self, o, rp, c, L):
        """G(x,y) - G_M(x-y) for the outer row o; sum over l with a smooth cutoff at L"""
        wv, g, d = self.wv, self.g, self.bg.d
        r = o['r']
        out = np.zeros(rp.shape, dtype=wv.w.dtype)
        L = min(L, wv.L)
        win = window(wv.l[:L + 1] / L) if d > 1 else np.ones(2)
        cf = self.degO[:L + 1] * win
        cf = cf.copy()
        cf[1] = 0.0
        kp = g.locate(rp)
        inside = rp <= g.edges[-1]
        inside &= rp >= g.edges[0]
        rl = np.minimum(r, rp)
        rg = np.maximum(r, rp)
        pw = rg ** (2.0 - d) if d > 1 else np.ones_like(rp)
        t = rl / rg
        # Z_l = t^l P_l(c)
        npt = rp.size
        if d == 1:
            Z = np.stack([np.ones(npt), c])
        else:
            Z = np.empty((L + 1, npt))
            Z[0] = 1.0
            x = c * t
            Z[1] = x
            t2 = t * t
            if d == 3:
                ra, rb = self.ra, self.rb
                for l in range(1, L):
                    Z[l + 1] = ra[l] * x * Z[l] - rb[l] * t2 * Z[l - 1]
            else:
                x2 = 2 * x
                for l in range(1, L):
                    Z[l + 1] = x2 * Z[l] - t2 * Z[l - 1]
        for left in (True, False):
            side = (rp <= r) if left else (rp > r)
            m = side & inside
            for k in np.unique(kp[m]):
                q = m & (kp == k)
                M = g.P.interp((rp[q] - g.mid[k]) / g.h[k]).T
                if left:
                    A = wv.eAT[:L + 1, k] * (o['eBS'][:L + 1] / wv.w[:L + 1])[:, None] - wv.eA[:L + 1, k] * (o['eB'][:L + 1] / wv.w0[:L + 1])[:, None]
                    B1 = wv.eA[1, k] * (o['eB'][1] / wv.w0[1])
                    g1 = (wv.psi[k] @ M) * o['pz'] + o['psi'] * (wv.qz[k] @ M)
                else:
                    A = wv.eBS[:L + 1, k] * (o['eAT'][:L + 1] / wv.w[:L + 1])[:, None] - wv.eB[:L + 1, k] * (o['eA'][:L + 1] / wv.w0[:L + 1])[:, None]
                    B1 = wv.eB[1, k] * (o['eA'][1] / wv.w0[1])
                    g1 = o['psi'] * (wv.pz[k] @ M) * (rp[q] ** (-wv.beta[1]) if d > 1 else 1.0) + (wv.psi[k] @ M) * o['qz']
                F = np.einsum('lj,lj->j', (A * cf[:, None]) @ M, Z[:, q]) * pw[q]
                tt = t[q] if d > 1 else 1.0
                g01 = tt * pw[q] * (B1 @ M)
                out[q] = F + self.degO[1] * c[q] * (g1 - g01)
        return out, inside

    def inner(self, r):
        """the inner integral of the sunset at |x| = r"""
        bg, d, g = self.bg, self.bg.d, self.g
        M = bg.M
        o = self.row(r)
        fx = g.ev(bg.f, np.array([r]))[0]
        v3x = num(bg.V3fun(fx))
        dWx = num(bg.Wfun(fx)) - bg.M2
        tot = 0.0
        parts = []
        far = abs(r - bg.Rr) > self.Lc and d > 1
        rmax = r + bg.Rr + self.Lc
        ed = self.rho_edges(r, rmax)
        for i in range(len(ed) - 1):
            e0, e1 = ed[i], ed[i + 1]
            if e0 >= rmax or (far and e0 >= 10.0):
                break
            e1 = min(e1, rmax) if d > 1 else e1
            rho = 0.5 * (e0 + e1) + 0.5 * (e1 - e0) * self.xg
            wr = 0.5 * (e1 - e0) * self.wg
            P = [(q, self.points(r, q)) for q in rho]
            sel = [(j, P[j]) for j in range(len(P)) if P[j][1] is not None]
            if not sel:
                continue
            rp = np.concatenate([u[1][0] for _, u in sel])
            c = np.concatenate([u[1][1] for _, u in sel])
            rh = np.concatenate([np.full(u[1][0].size, u[0]) for _, u in sel])
            w = np.concatenate([wr[j] * u[1][2] for j, u in sel])
            L = int(max(self.Lmin, min(self.wv.L, self.cL * max(r, 1.0) / max(e0, 1e-3))))
            dG, ins = self.deltaG(o, rp, c, L)
            G0 = G_free(d, M, rh)
            G = G0 + dG
            v3y = np.where(ins, bg.V3fun(g.ev(bg.f, np.clip(rp, g.edges[0], g.edges[-1]))), v3x)
            val = w @ (v3x * v3y * G ** 3 - v3x ** 2 * G0 ** 3)
            tot += val
            parts.append(val)
        tail = 0.0
        if d == 3:
            tail = -(v3x ** 2 * dWx / (8 * np.pi ** 2)) * KAPPA_W * (r / self.wv.L) ** 2
            if self.D is not None:                               # next order: 6 G_free G_reg(x,x) times the cut-off part of G
                tail -= 9 / (16 * np.pi) * v3x ** 2 * dWx * g.ev(self.D, np.array([r]))[0] * KAPPA_3 * (r / self.wv.L) ** 3
        self.tailsum = tail
        return tot + tail + v3x ** 2 * I3_hom(d, M), parts

    def run(self):
        bg, d = self.bg, self.bg.d
        v = np.array([self.inner(r)[0] for r in self.ro])
        out = num(bg.V3fun(bg.f_out)) ** 2 * I3_hom(d, bg.M)
        self.sx = v
        x = bg.Om * (self.wo @ (self.ro ** (d - 1) * (v - out))) / 12
        if self.lo > 0:
            Mi = np.sqrt(bg.Mi2)
            x += bg.Om / d * self.lo ** d * (num(bg.V3fun(bg.f_in)) ** 2 * I3_hom(d, Mi) - out) / 12
        return x


def two_loop(droplet, L, **options):
    """all graphs with partial waves up to L; the sum is X"""
    from calculations.droplets.two_loop.waves import Waves
    waves = Waves(droplet, L)
    D, _ = waves.coincident()
    out = local_graphs(waves, D)
    sunset = Sunset(waves, **options)
    sunset.D = D
    out['xs'] = sunset.run()
    out['X'] = out['x8'] + out['xd'] + out['xs'] + out['j1'] + out['j2']
    return out
