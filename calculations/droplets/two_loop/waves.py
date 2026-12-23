"""Critical droplet of the phi^4 theory, and the waves on it: profile, partial waves, and propagator in one, two, and three dimensions.

Units: mass 1 of the metastable phase without a field.  The field f is -1 outside and +1 inside, and the action is

    (1/hbar) int d^dx [(grad f)^2/2 + V(f) - eta f],        V = (f^2 - 1)^2/8,        hbar = u/3 with the coupling u of the phi^4 theory.

Partial waves:  G(x, y) = sum_l deg_l/Omega_d P_l(cos) G_l(r, r'),  G_l = U_l(r_<) V_l(r_>)/w_l,

    U_l = r^l exp(at_l) T_l,      V_l = r^(-beta_l) exp(bt_l) S_l,      beta_l = l + d - 2 for d >= 2, 0 for d = 1.

r^l exp(at_l) and r^(-beta_l) exp(bt_l) are the regular and the decaying solution for the mass M of the outer phase, modified Bessel functions.  T and S obey T'' + alpha T' =
(W - M^2) T with W = V''(f) and are smooth, also for l of several thousand.  They are calculated by collocation on radial panels.  For l = 1 the propagator is the one without the
translations of the droplet.  The unstable mode l = 0 enters with its negative eigenvalue.  This module is used by graphs.py, flat_wall.py, and weight.py; it prints nothing.
"""
import numpy as np
from numpy.polynomial import legendre as Lg
from numpy.polynomial.legendre import leggauss
from scipy.special import kve, polygamma, zeta


# ------------------------------------------------------------------------------------------------- integration on panels
def lobatto(p):
    c = np.zeros(p)
    c[-1] = 1.0
    dc = Lg.legder(c)
    ddc = Lg.legder(dc)
    x = np.sort(Lg.legroots(dc).real)
    for _ in range(5):
        x = x - Lg.legval(x, dc) / Lg.legval(x, ddc)
    x = np.concatenate([[-1.0], x, [1.0]])
    w = 2.0 / (p * (p - 1) * Lg.legval(x, c) ** 2)
    return x, w


class Panel:
    """panel [-1, 1] with p Gauss-Lobatto nodes: differentiation D and integration J, JR from both ends"""

    def __init__(self, p):
        self.p = p
        self.x, self.w = lobatto(p)
        d = self.x[:, None] - self.x[None, :]
        np.fill_diagonal(d, 1.0)
        self.bw = 1.0 / d.prod(axis=1)
        D = (self.bw[None, :] / self.bw[:, None]) / d
        np.fill_diagonal(D, 0.0)
        np.fill_diagonal(D, -D.sum(axis=1))
        self.D = D
        V = Lg.legvander(self.x, p - 1)
        Vi = np.linalg.inv(V)
        P = Lg.legvander(self.x, p)
        I = np.zeros((p, p))
        I[:, 0] = self.x + 1.0
        for n in range(1, p):
            I[:, n] = (P[:, n + 1] - P[:, n - 1]) / (2 * n + 1)
        self.J = I @ Vi                       # J_ij = Int_{-1}^{x_i} l_j
        self.JR = self.J[-1][None, :] - self.J      # Int_{x_i}^{1} l_j

    def interp(self, xi):
        """matrix (len(xi), p): values at xi from nodal values"""
        d = xi[:, None] - self.x[None, :]
        hit = np.abs(d) < 1e-15
        d = np.where(hit, 1.0, d)
        t = self.bw / d
        M = t / t.sum(axis=1, keepdims=True)
        if hit.any():
            i, j = np.nonzero(hit)
            M[i] = 0.0
            M[i, j] = 1.0
        return M


class Grid:
    def __init__(self, edges, p=16):
        self.edges = np.asarray(edges, float)
        self.P = Panel(p)
        self.p = p
        self.N = len(edges) - 1
        self.h = 0.5 * np.diff(self.edges)
        self.mid = 0.5 * (self.edges[1:] + self.edges[:-1])
        self.r = self.mid[:, None] + self.h[:, None] * self.P.x[None, :]
        self.r[:, 0] = self.edges[:-1]
        self.r[:, -1] = self.edges[1:]
        self.w = self.h[:, None] * self.P.w[None, :]

    def locate(self, r):
        k = np.searchsorted(self.edges, r, side='right') - 1
        return np.clip(k, 0, self.N - 1)

    def ev(self, vals, r):
        """interpolate nodal array vals[..., N, p] at points r"""
        r = np.atleast_1d(np.asarray(r, float))
        k = self.locate(r)
        out = np.empty(vals.shape[:-2] + r.shape, dtype=vals.dtype)
        for q in np.unique(k):
            m = k == q
            M = self.P.interp((r[m] - self.mid[q]) / self.h[q])
            out[..., m] = vals[..., q, :] @ M.T
        return out

    def cumL(self, g):
        """Int_{r_0}^{r} g at the nodes"""
        loc = (g @ self.P.J.T) * self.h[:, None]
        tot = loc[..., :, -1]
        return loc + np.concatenate([np.zeros(tot.shape[:-1] + (1,)), np.cumsum(tot, axis=-1)[..., :-1]], axis=-1)[..., None]

    def cumR(self, g):
        """Int_{r}^{r_end} g at the nodes"""
        loc = (g @ self.P.JR.T) * self.h[:, None]
        tot = loc[..., :, 0]
        rev = np.cumsum(tot[..., ::-1], axis=-1)[..., ::-1]
        return loc + np.concatenate([rev[..., 1:], np.zeros(tot.shape[:-1] + (1,))], axis=-1)[..., None]

    def quad(self, g):
        return (g * self.w).sum(axis=(-1, -2))

    def diff(self, g):
        return (g @ self.P.D.T) / self.h[:, None]


# ---------------------------------------------------------------------------------------------------------------- droplets
def cheb(N):
    x = np.cos(np.pi * np.arange(N + 1) / N)
    c = np.ones(N + 1)
    c[0] = c[-1] = 2.0
    c = c * (-1.0) ** np.arange(N + 1)
    X = np.tile(x, (N + 1, 1)).T
    dX = X - X.T
    D = np.outer(c, 1.0 / c) / (dX + np.eye(N + 1))
    D -= np.diag(D.sum(axis=1))
    return D, x


def omega(d):
    return {1: 2.0, 2: 2 * np.pi, 3: 4 * np.pi}[d]


def bessel_ratio_I(nu0, L, x):
    """I_{nu+1}(x)/I_nu(x) for nu = nu0 + l, l = 0..L; x array (any shape). Returns (L+1,)+x.shape"""
    x = np.asarray(x)
    top = L + 60
    nu = nu0 + top
    R = x / (nu + 1 + np.sqrt((nu + 1) ** 2 + x * x))
    out = np.empty((L + 1,) + x.shape, dtype=R.dtype)
    for l in range(top, 0, -1):
        if l <= L:
            out[l] = R
        nu = nu0 + l
        R = x / (2 * nu + x * R)          # R_{nu-1} = 1/(2 nu/x + R_nu)
    out[0] = R
    return out


def bessel_ratio_K(nu0, L, x):
    """K_{nu-1}(x)/K_nu(x), nu = nu0 + l (x > 0; x = 0 gives 0 for nu > 0)"""
    x = np.asarray(x)
    out = np.empty((L + 1,) + x.shape, dtype=(x * 1.0).dtype)
    if nu0 == 0.5:
        q = np.ones_like(x)
    elif nu0 == 0.0:
        with np.errstate(all='ignore'):
            q = kve(1, x) / kve(0, x)
    else:
        raise ValueError
    out[0] = q
    for l in range(1, L + 1):
        nu = nu0 + l - 1
        with np.errstate(all='ignore'):
            q = x / (2 * nu + x * q) if nu > 0 else 1.0 / q
        out[l] = q
    return out


def num(z):
    z = complex(z)
    return z.real if z.imag == 0 else z


def root(eta, f):
    """minimum of the tilted potential continued from f = -1 or +1"""
    for _ in range(60):
        f = f - (0.5 * f * (f * f - 1) - eta) / (0.5 * (3 * f * f - 1))
    return f


class Background:
    """what all solutions have in common: derivatives of the potential at the nodes, outer mass M, action S"""

    def finish(self):
        self.Om = omega(self.d)
        r = self.g.r
        self.W = self.Wfun(self.f)
        self.V3 = self.V3fun(self.f)
        self.V4 = self.V4fun(self.f)
        self.M2 = num(self.Wfun(self.f_out))
        self.M = np.sqrt(self.M2)
        self.Mi2 = num(self.Wfun(self.f_in)) if np.isfinite(self.f_in) else np.nan
        self.Rr = float(np.real(self.R0))
        self.dW = self.W - self.M2
        self.S = self.Om / self.d * self.g.quad(r ** (self.d - 1) * self.fp ** 2)
        with np.errstate(all='ignore'):
            lap = self.dVfun(self.f) - self.eta                       # Laplacian of f_b
            h = lap - self.d * self.fp / r                          # f'' - f'/r
        if r[0, 0] == 0:
            h[0, 0] = 0.0
        self.lap, self.hh = lap, h


class Phi4Droplet(Background):
    """critical droplet: the radius R0, at which the profile vanishes, is given, and the field eta is calculated"""

    def __init__(self, R0, d=3, Lw=30.0, N=None, plen=2.0, p=16, c0=None, Rguess=None):
        """for a complex radius: f(R0) = c0 at a real point R0, and the complex radius Rguess as the start of the iteration"""
        self.d, self.R0 = d, R0
        Rg = R0 if Rguess is None else Rguess
        self.V4fun = lambda f: 3.0 + 0 * f
        self.V3fun = lambda f: 3.0 * f
        self.Wfun = lambda f: 0.5 * (3 * f * f - 1)
        self.dVfun = lambda f: 0.5 * f * (f * f - 1)
        Rr = float(np.real(R0))
        a = max(Rr - Lw, 0.0)
        b = Rr + Lw
        cx = np.iscomplexobj(np.array(R0)) or c0 is not None
        if N is None:
            N = 380 if a > 0 else int(140 + 240 * (b - a) / 60)
        D, x = cheb(N)
        r = 0.5 * (a + b) + 0.5 * (b - a) * x                # r[0] = b, r[N] = a
        D1 = D * (2.0 / (b - a))
        D2 = D1 @ D1
        w = np.ones(N + 1)
        w[0] = w[-1] = 0.5
        bw = w * (-1.0) ** np.arange(N + 1)
        x0 = (2 * R0 - a - b) / (b - a)
        t = bw / (x0 - x)
        crow = t / t.sum()
        eta = (d - 1) / (3.0 * Rg)
        f = -np.tanh((r - Rg) / 2.0) + eta
        rs = r.copy()
        rs[rs == 0] = 1.0
        n1 = float(d - 1)
        for it in range(80):
            fm, fp = root(eta, -1.0 + 0 * eta), root(eta, 1.0 + 0 * eta)
            m2 = (3 * fm ** 2 - 1) / 2
            m2p = (3 * fp ** 2 - 1) / 2
            mm, mp = np.sqrt(m2), np.sqrt(m2p)
            F = np.zeros(N + 2, dtype=complex if cx else float)
            J = np.zeros((N + 2, N + 2), dtype=F.dtype)
            F[:N + 1] = D2 @ f + (n1 / rs) * (D1 @ f) - 0.5 * f * (f * f - 1) + eta
            J[:N + 1, :N + 1] = D2 + np.diag(n1 / rs) @ D1 - np.diag(0.5 * (3 * f * f - 1))
            J[:N + 1, N + 1] = 1.0
            if d == 3:
                kb = mm + 1.0 / b
                ka = mp / np.tanh(mp * a) - 1.0 / a if a > 0 else 0.0
            elif d == 2:
                kb = mm * kve(1, mm * b) / kve(0, mm * b)
                from scipy.special import ive
                ka = mp * ive(1, mp * a) / ive(0, mp * a) if a > 0 else 0.0
            else:
                kb = mm
                ka = mp * np.tanh(mp * a) if a > 0 else 0.0
            J[0, :] = 0
            J[0, :N + 1] = D1[0, :]
            J[0, 0] += kb
            J[0, N + 1] = -kb / m2
            F[0] = D1[0, :] @ f + kb * (f[0] - fm)
            J[N, :] = 0
            J[N, :N + 1] = D1[N, :]
            if a > 0:
                J[N, N] -= ka
                J[N, N + 1] = ka / m2p
                F[N] = D1[N, :] @ f - ka * (f[N] - fp)
            else:
                F[N] = D1[N, :] @ f
            J[N + 1, :N + 1] = crow
            F[N + 1] = crow @ f - (0.0 if c0 is None else c0)
            dl = np.linalg.solve(J, -F)
            f = f + dl[:N + 1]
            eta = eta + dl[N + 1]
            if np.abs(dl).max() < 5e-13:
                break
        self.newton = (it, np.abs(dl).max())
        self.eta = eta
        self.eps = 3 * eta
        self.f_out, self.f_in = root(eta, -1.0 + 0 * eta), root(eta, 1.0 + 0 * eta)
        # radial panels, aligned with Re R0
        nl = int(np.ceil((Rr - a) / plen))
        nr = int(np.ceil((b - Rr) / plen))
        edges = np.concatenate([np.linspace(a, Rr, nl + 1), np.linspace(Rr, b, nr + 1)[1:]])
        if d == 2 and a == 0:                                  # K_0 has a logarithm at the origin
            edges = np.concatenate([[0.0], edges[1] * np.array([0.002, 0.02, 0.1, 0.35]), edges[1:]])
        self.g = Grid(edges, p)

        def ip(v, rr):
            xx = (2 * rr - a - b) / (b - a)
            q = xx[..., None] - x
            hit = np.abs(q) < 1e-15
            q = np.where(hit, 1.0, q)
            t = bw / q
            o = (t @ v) / t.sum(-1)
            if hit.any():
                ii = np.nonzero(hit)
                o[ii[:-1]] = v[ii[-1]]
            return o
        self.f = ip(f, self.g.r)
        self.fp = ip(D1 @ f, self.g.r)
        self.finish()


class CubicBounce1d(Background):
    """one dimension, V = q^2/2 - q^3/2, with the solution 1/cosh^2(x/2); known two-loop coefficient -169/64"""

    def __init__(self, Lw=36.0, plen=1.5, p=16):
        self.d = 1
        self.R0 = 0.0
        self.eta = 0.0
        self.V4fun = lambda f: 0 * f
        self.V3fun = lambda f: -3.0 + 0 * f
        self.Wfun = lambda f: 1 - 3 * f
        self.dVfun = lambda f: f - 1.5 * f * f
        self.f_out = 0.0
        self.f_in = np.nan
        self.g = Grid(np.linspace(0, Lw, int(np.ceil(Lw / plen)) + 1), p)
        r = self.g.r
        self.f = 1 / np.cosh(r / 2) ** 2
        self.fp = -self.f * np.tanh(r / 2)
        self.finish()


# ----------------------------------------------------------------------------------------------------------- partial waves
class Waves:
    def __init__(self, bg, L):
        g = bg.g
        self.bg, self.g, self.L = bg, g, L
        d, M = bg.d, bg.M
        if d == 1:
            L = self.L = 1
        l = np.arange(L + 1, dtype=float)
        self.l = l
        r = g.r
        N, p = r.shape
        nu0 = d / 2.0 - 1.0
        self.nu = l + nu0
        if d == 1:
            self.deg = np.array([1.0, 1.0])
            beta = np.zeros(2)
            at1 = np.stack([M * np.tanh(M * r), M / np.tanh(np.where(r > 0, M * r, 1.0)) - 1 / np.where(r > 0, r, 1.0)])
            at1[1][r == 0] = 0.0
            bt1 = np.full((2, N, p), -M)
        else:
            self.deg = (2 * l + 1) if d == 3 else np.where(l == 0, 1.0, 2.0)
            beta = l + d - 2
            at1 = M * bessel_ratio_I(nu0, L, M * r)
            bt1 = -M * bessel_ratio_K(nu0, L, M * r)
        self.beta = beta
        with np.errstate(all='ignore'):
            alT = 2 * at1 + ((2 * l + d - 1)[:, None, None]) / r
            alS = 2 * bt1 + ((d - 1 - 2 * beta)[:, None, None]) / r
        if r[0, 0] == 0:
            z = (d - 1 - 2 * beta) == 0
            alS[z, 0, 0] = 2 * bt1[z, 0, 0]
            if d == 2:
                bt1[:, 0, 0] = 0.0
        self.at1, self.bt1, self.alT, self.alS = at1, bt1, alT, alS
        # logs of the reference functions, normalized at the node nearest to R0
        kc = min(int(np.searchsorted(g.edges, bg.Rr, side='right') - 1), N - 1)
        kc = max(kc, 0)
        if bg.R0 == 0:
            kc = 1
        self.kc = kc
        at = g.cumL(at1)
        at = at - at[:, kc, 0][:, None, None]
        bt = g.cumL(bt1)
        bt = bt - bt[:, kc, 0][:, None, None]
        self.at, self.bt = at, bt
        a = g.edges[0]
        if a > 0:
            mi = np.sqrt(bg.Mi2)
            yi = mi * bessel_ratio_I(nu0, L, np.array([mi * a]))[:, 0]
            P0 = yi - at1[:, 0, 0]
        else:
            P0 = np.zeros(L + 1)
        self.T, self.Tp = self.right(bg.dW, np.ones(L + 1), P0, 0, N)
        self.S_, self.Sp = self.left(bg.dW, np.ones(L + 1), np.zeros(L + 1), N, 0)
        rc = r[kc, 0]
        ew = d - 1 + l - beta
        y_z = (l + beta) / rc + at1[:, kc, 0] - bt1[:, kc, 0]
        pre = rc ** ew
        T, Tp, S, Sp = (q[:, kc, 0] for q in (self.T, self.Tp, self.S_, self.Sp))
        self.w0 = pre * y_z
        self.w = pre * (T * S * y_z + Tp * S - T * Sp)
        self.eA = np.exp(at)
        self.eB = np.exp(bt)
        if d == 1:
            self.eA[1] *= r
        self.eAT = self.eA * self.T
        self.eBS = self.eB * self.S_
        self.zero_mode()

    # collocation on each panel; al: coefficient of the first derivative
    def right(self, dW, T0, P0, k0, k1, sel=slice(None)):
        g, Pn = self.g, self.g.P
        al = self.alT[sel]
        n = al.shape[0]
        p = g.p
        T = np.zeros((n, g.N, p), dtype=np.result_type(al, dW, T0))
        P = np.zeros_like(T)
        T0 = T0.copy()
        P0 = P0.copy()
        for k in range(k0, k1):
            h = g.h[k]
            u = dW[k, 1:]
            A = np.broadcast_to(Pn.D[1:, 1:] / h - u[:, None] * (h * Pn.J[1:, 1:]), (n, p - 1, p - 1)).astype(T.dtype)
            i = np.arange(p - 1)
            A[:, i, i] += al[:, k, 1:]
            rhs = u[None, :] * (T0[:, None] + h * Pn.J[1:, 0][None, :] * P0[:, None]) - Pn.D[1:, 0][None, :] / h * P0[:, None]
            q = np.linalg.solve(A, rhs[..., None])[..., 0]
            P[:, k, 0] = P0
            P[:, k, 1:] = q
            T[:, k] = T0[:, None] + h * (P[:, k] @ Pn.J.T)
            T0 = T[:, k, -1].copy()
            P0 = P[:, k, -1].copy()
        return T, P

    def left(self, dW, S0, P0, k1, k0, sel=slice(None)):
        g, Pn = self.g, self.g.P
        al = self.alS[sel]
        n = al.shape[0]
        p = g.p
        S = np.zeros((n, g.N, p), dtype=np.result_type(al, dW, S0))
        P = np.zeros_like(S)
        S0 = S0.copy()
        P0 = P0.copy()
        for k in range(k1 - 1, k0 - 1, -1):
            h = g.h[k]
            u = dW[k, :-1]
            A = np.broadcast_to(Pn.D[:-1, :-1] / h + u[:, None] * (h * Pn.JR[:-1, :-1]), (n, p - 1, p - 1)).astype(S.dtype)
            rhs = u[None, :] * (S0[:, None] - h * Pn.JR[:-1, -1][None, :] * P0[:, None]) - Pn.D[:-1, -1][None, :] / h * P0[:, None]
            i = np.arange(p - 1)
            c = al[:, k, :-1]
            bad = ~np.isfinite(c)
            A[:, i, i] += np.where(bad, 0.0, c)
            if bad.any():                                   # r = 0: regular solution, S'(0) = 0
                ib = np.nonzero(bad)
                A[ib[0], ib[1], :] = 0.0
                A[ib[0], ib[1], ib[1]] = 1.0
                rhs[ib] = 0.0
            q = np.linalg.solve(A, rhs[..., None])[..., 0]
            P[:, k, -1] = P0
            P[:, k, :-1] = q
            S[:, k] = S0[:, None] - h * (P[:, k] @ Pn.JR.T)
            S0 = S[:, k, 0].copy()
            P0 = P[:, k, 0].copy()
        return S, P

    def zero_mode(self):
        """propagator for l = 1 without the translations:  G_1 = psi(r_<) p(r_>) + psi(r_>) q(r_<), orthogonal to psi"""
        g, bg, d = self.g, self.bg, self.bg.d
        r = g.r
        kc = self.kc
        N = g.N
        rl = r if d != 1 else np.ones_like(r)                # for d = 1 the factor r is already in eA
        with np.errstate(all='ignore'):
            U = rl * self.eAT[1]
            V = self.eBS[1] * (r ** (-self.beta[1]) if d > 1 else 1.0)
        cU = U[kc, 0]
        cV = V[kc, 0]
        psi = np.where(np.arange(N)[:, None] < kc, U / cU, V / cV)
        rc = r[kc, 0]
        # logarithmic mismatch of the two solutions = accuracy of the zero mode
        yU = 1 / rc + self.at1[1, kc, 0] + self.Tp[1, kc, 0] / self.T[1, kc, 0]
        yV = -self.beta[1] / rc + self.bt1[1, kc, 0] + self.Sp[1, kc, 0] / self.S_[1, kc, 0]
        self.zm_mismatch = yU - yV
        w = r ** (d - 1)
        A = g.cumL(w * psi ** 2)
        B = g.cumR(w * psi ** 2)
        a = g.edges[0]
        if a > 0:
            A = A + psi[0, 0] ** 2 * a ** (d - 1) / (2 * np.sqrt(bg.Mi2))
        B = B + psi[-1, -1] ** 2 * g.edges[-1] ** (d - 1) / (2 * bg.M)
        nrm = A[kc, 0] + B[kc, 0]
        psi = psi / np.sqrt(nrm)
        A = np.where(np.arange(N)[:, None] < kc, A, nrm - B) / nrm
        B = np.where(np.arange(N)[:, None] < kc, 1 - A, B / nrm)
        # second solution phi2 with phi2(rc) = 0, r^(d-1)(psi' phi2 - psi phi2') = 1
        sl = -1.0 / (rc ** (d - 1) * psi[kc, 0])             # phi2'(rc)
        # right part: phi2 = r e^{at} T~ ; left part: phi2 = r^-beta e^{bt} S~
        fU = rl * self.eA[1]
        with np.errstate(all='ignore'):
            fV = self.eB[1] * (r ** (-self.beta[1]) if d > 1 else 1.0)
        sel = slice(1, 2)
        Tt, _ = self.right(bg.dW, np.zeros(1), np.array([sl / fU[kc, 0]]), kc, N, sel)
        St, _ = self.left(bg.dW, np.zeros(1), np.array([sl / fV[kc, 0]]), kc, 0, sel)
        with np.errstate(all='ignore'):
            phi2 = np.where(np.arange(N)[:, None] < kc, fV * St[0], fU * Tt[0])
            g1 = w * psi * phi2
        if r[0, 0] == 0:
            g1[0, 0] = 0.0
        C = g.cumL(g1)
        C = C - C[kc, 0]
        b1 = self.beta[1]                                          # p(r) = r^(-beta_1) pz(r), pz smooth at the origin
        rb = r ** b1 if d > 1 else np.ones_like(r)
        ph = np.where(np.arange(N)[:, None] < kc, self.eB[1] * St[0], fU * Tt[0] * rb)      # phi2 r^beta
        with np.errstate(all='ignore'):
            q = psi * C - phi2 * A
        if r[0, 0] == 0:
            q[0, 0] = 0.0
        pz = ph * B + rb * psi * C
        gp = r ** (d - 1 - b1) * psi * pz if d > 1 else psi * pz     # w psi p
        # orthogonality: Int G1(r,r') psi(r') = 0  -> constant c
        with np.errstate(all='ignore'):
            I = pz / rb * g.cumL(w * psi ** 2) + psi * g.cumL(w * psi * q) + psi * g.cumR(gp) + q * g.cumR(w * psi ** 2)
        j = (kc, 0)
        c = -I[j] / psi[j]
        self.zm_orth = np.nanmax(np.abs((I + c * psi)[max(kc - 5, 1):kc + 5]))
        self.psi, self.pz, self.qz = psi, pz + c * psi * rb, q
        self.rb1 = rb
        self.zm_norm = nrm

    def lndet(self, absneg=False):
        """logarithm of the determinant without translations, d = 3, dimensional regularization:
        sum over (2l + 1) [ln(w_l/w0_l) - first order] - M/(4 pi) int (W - M^2);  l = 1 with the derivative with respect to the eigenvalue;  large l from the second order in W - M^2"""
        bg, g, L = self.bg, self.g, self.L
        r = g.r
        l = self.l
        nu = l + 0.5
        a = g.edges[0]
        dW = bg.dW
        assert bg.d == 3
        ratio = self.w / self.w0
        U = r * self.eAT[1]
        with np.errstate(all='ignore'):
            gI = r ** 2 * U * self.eBS[1] / r ** 2
        if r[0, 0] == 0:
            gI[0, 0] = 0.0
        lr = np.log(ratio + 0j)
        if absneg:
            lr[0] = np.log(-ratio[0] + 0j)                      # modulus of the unstable mode
        lr[1] = np.log(g.quad(gI) / self.w0[1] + 0j)
        born = np.array([g.quad(r * self.eA[k] * self.eB[k] * dW) / self.w0[k] for k in range(L + 1)])
        A2 = np.empty(L + 1, dtype=born.dtype)
        for k in range(L + 1):
            A2[k] = -g.quad(r ** 3 * dW ** 2 * (1 + bg.M2 * r * r / nu[k] ** 2) ** -1.5) / (8 * nu[k] ** 3)
        first = -bg.M * g.quad(r * r * dW)
        dWi = None
        if a > 0:                                              # interior r < a: homogeneous phase f_in
            mi = np.sqrt(bg.Mi2)
            dWi = bg.Mi2 - bg.M2
            # ln[u_in(a)/u0(a)] normalized at the origin = Int_0^a (y_in - y_0) dr
            x, w = leggauss(60)
            q = 0.5 * a * (x + 1)
            wq = 0.5 * a * w
            yi = mi * bessel_ratio_I(0.5, L, mi * q)
            y0 = bg.M * bessel_ratio_I(0.5, L, bg.M * q)
            lr = lr + (yi - y0) @ wq
            # Born: Int_0^a r^2 dr i_l k_l M ...  = Int r I K
            K = bessel_ratio_K(0.5, L, bg.M * q)
            IK = 1 / (bg.M * q * bessel_ratio_I(0.5, L, bg.M * q) + 2 * nu[:, None] + bg.M * q * K)
            born = born + dWi * (IK * q) @ wq
            A2 = A2 - np.array([(wq @ (q ** 3 * (1 + bg.M2 * q * q / n ** 2) ** -1.5)) * dWi ** 2 / (8 * n ** 3) for n in nu])
            first = first - bg.M * dWi * a ** 3 / 3
        t = (2 * l + 1) * (lr - born - A2)
        P = np.cumsum(t)
        # exact sum of the uniform term over all l
        n = np.arange(6000) + 0.5
        def Fsum(z2):
            v = (n / (n * n + z2) ** 1.5).sum()
            N = 6000.0
            return v + 1 / np.sqrt(N * N + z2) + (z2 - 2 * N * N) / (N * N + z2) ** 2.5 / 24
        tot = -0.25 * sum((g.w[i, j] * r[i, j] ** 3 * dW[i, j] ** 2) * Fsum(bg.M2 * r[i, j] ** 2) for i in range(g.N) for j in range(g.p) if abs(dW[i, j]) > 1e-9)
        if a > 0:
            tot = tot - 0.25 * dWi ** 2 * sum(wq[i] * q[i] ** 3 * Fsum(bg.M2 * q[i] ** 2) for i in range(60))
        # remainder ~ L^-3
        Ls = np.array([L // 2, 3 * L // 4, L])
        X = np.stack([np.ones(3), (Ls + 1.0) ** -3, (Ls + 1.0) ** -5], 1)
        Pinf = np.linalg.solve(X, P[Ls])[0]
        self.lndet_err = abs(Pinf - P[L])
        return first + tot + Pinf

    def coincident(self):
        """G(x, x): in dimensional regularization for d = 3, with normal ordering at the mass 1 for d = 2; also the terms of the sum over l"""
        bg, d, g = self.bg, self.bg.d, self.g
        r = g.r
        M = bg.M
        with np.errstate(all='ignore'):
            pre = r ** (2.0 - d) if d > 1 else np.ones_like(r)
            dGl = (self.eAT * self.eBS / self.w[:, None, None] - self.eA * self.eB / self.w0[:, None, None]) * pre
            G1 = self.psi * (self.pz / self.rb1 + self.qz)
            G01 = self.eA[1] * self.eB[1] / self.w0[1] * pre
        dGl[1] = G1 - G01
        if r[0, 0] == 0:                                        # origin: only l = 0 contributes
            dGl[1:, 0, 0] = 0.0
            if d == 3:                                          # limit from the neighboring nodes
                dGl[0, 0, 0] = np.polyfit(g.r[0, 1:9], dGl[0, 0, 1:9], 7)[-1]
        terms = self.deg[:, None, None] / bg.Om * dGl
        if d == 1:
            return terms.sum(0) + 1 / (2 * M), terms
        L = self.L
        part = np.cumsum(terms, axis=0)
        if d == 3:
            tail = lambda n: -(bg.dW * r / (8 * np.pi)) * polygamma(1, n + 1.5)
            free = -M / (4 * np.pi)
        else:
            tail = lambda n: -(bg.dW * r * r / (4 * np.pi)) * zeta(3, n + 1.0)
            free = -np.log(M) / (2 * np.pi)
        L2 = L // 2
        e1 = part[L] + tail(L)
        e2 = part[L2] + tail(L2)
        k = 3 if d == 3 else 4
        q = ((L + 1.0) / (L2 + 1.0)) ** k
        D = e1 + (e1 - e2) / (q - 1)
        self.coinc_err = np.abs(D - e1).max()
        return D + free, terms
