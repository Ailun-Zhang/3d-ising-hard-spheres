"""Taylor coefficients of f at z = 0 and the susceptibility maximum at fixed field, from LOCAL fits only.

  window 0:    lines with |z| < 1;       M = u_h'(h) u_h^(1/delta) P(u_t u_h^(-1/Delta)) + h (x0 + x1 t),  P = polynomial about 0
  window p:    lines with 1 < z < 3;     same with P = polynomial about z ~ 2
  coexistence: line h = 0+, T < T_c;     M = B |t|^beta (1 + e1 t + e2 t^2)
with u_t = t + a1 t^2 + a2 t^3, u_h = h (1 + c1 t + c2 t^2).  The three fits are independent of each other: separate data,
separate correction parameters.  Then
  Bc = P(0),  z0 = (B/Bc)^(1/beta),  b_k = P_k / (P_0 z0^k),   chi_max/chi(t=0) = max_z [P/delta - z P'/Delta] / (P(0)/delta).
Data: M, dM/dh, dM/dbeta at D = 0.655.

    python calculations/simulation/analysis/local_taylor.py       1 min
"""
import numpy as np
from scipy.optimize import least_squares
import collect as C
import eosfit as F
import scaling_fit as FI
import pool as PO
import points as P
from eosfit import jconst, jmul, jpow, jpoly, POS

NB = 5
WIN0 = lambda zn: zn in ("z-00.80", "z-00.50", "z-00.25", "z+00.00", "z+00.20", "z+00.40", "z+00.60", "z+00.80")
WINP = lambda zn: zn in ("z+01.20", "z+01.40", "z+01.70", "z+02.00", "z+02.40", "z+02.80")
PRI = dict(a1=30.0, c1=30.0, x0=10.0, a2=100.0, c2=100.0, x1=30.0)        # width of the priors (center 0)
KEY = ["a1", "c1", "x0", "a2", "c2", "x1"]


def jets(t, h, zc, p, c, g=()):
    T, H = jconst(t), jconst(h)
    T[POS[(1, 0)]] = 1
    H[POS[(0, 1)]] = 1
    T2 = jmul(T, T)
    ut = T + c[0] * T2 + c[3] * jmul(T2, T)
    fac = c[1] * T + c[4] * T2
    fac[0] = fac[0] + 1
    uh = jmul(H, fac)
    y = jmul(ut, jpow(uh, -1 / F.GAP))
    y[0] = y[0] - zc
    M = jmul(jmul(fac, jpow(uh, 1 / F.DEL)), jpoly(p, y))
    if len(g):
        w = jmul(jpow(uh, F.OMEGA * F.NU / F.GAP), jpoly(np.asarray(g, float), y))
        w[0] = w[0] + 1
        M = jmul(M, w)
    bg = c[5] * T
    bg[0] = bg[0] + c[2]
    return M + jmul(H, bg)


def fit(D, zc, deg, ng=0, wg=0.01, pri=1.0, p0=1.0):
    """returns coefficients p (about zc), covariance, chi2, ndof"""
    n = deg + 1

    def fun(q):
        z = D.resid(jets(D.t, D.h, zc, q[:n], q[n:n + 6], q[n + 6:]))
        return np.concatenate([z, [v / (PRI[k] * pri) for v, k in zip(q[n:n + 6], KEY)], q[n + 6:] / wg])
    q = np.zeros(n + 6 + ng)
    q[0] = p0
    s = least_squares(fun, q, jac="3-point", method="trf", x_scale="jac", ftol=1e-13, xtol=1e-13, gtol=1e-13, max_nfev=300)
    J = s.jac
    sc = np.sqrt((J * J).sum(0))
    cov = np.linalg.inv((J / sc).T @ (J / sc)) / np.outer(sc, sc)
    return s.x, cov, 2 * s.cost, D.ndata - n - (3 if pri else 0) - 0, s


def coexist(pts, levels, deg=2):
    """B from M and dM/dbeta on the coexistence line"""
    t, v, Ci = [], [], []
    for lev in levels:
        tag = f"zminf_x{lev}_L{P.LEVELS[lev][1]}" if lev in P.LEVELS else None
        p = pts.get(tag)
        if p is None:
            continue
        a, c, n = p.table(["m", "me"])
        c = c * (n - 1) / (n - 4)
        t.append(FI.MO.MODELS["d655"]["bc"] - p.beta)
        v.append(a)
        Ci.append(np.linalg.inv(np.linalg.cholesky(c)))
    t = np.array(t)
    A, y = [], []
    for ti, vi, Wi in zip(t, v, Ci):
        x = abs(ti)
        # M = B x^beta (1 + e1 t + e2 t^2), t = -x;  dM/dbeta = -dM/dt = dM/dx
        m = [x ** (F.BETA + k) * (-1) ** k for k in range(deg + 1)]
        d = [(F.BETA + k) * x ** (F.BETA + k - 1) * (-1) ** k for k in range(deg + 1)]
        A.append(Wi @ np.array([m, d]))
        y.append(Wi @ vi)
    A, y = np.vstack(A), np.concatenate(y)
    q, *_ = np.linalg.lstsq(A, y, rcond=None)
    cov = np.linalg.inv(A.T @ A)
    return q[0], np.sqrt(cov[0, 0]), ((y - A @ q) ** 2).sum(), len(y) - deg - 1


def taylor(q, B, zc=0.0):
    """b_1..b_NB from the coefficients about zero"""
    z0 = (B / q[0]) ** (1 / F.BETA)
    return np.array([q[k] / q[0] / z0 ** k for k in range(1, NB + 1)])


def peak(q, n, zc, B, Bc):
    """position (normalized) and height over the t = 0 value"""
    po = np.polynomial.polynomial
    p = q[:n]
    dp = po.polyder(p)
    # chi(y) = P/delta - (y + zc) P'/Delta
    c = po.polysub(p / F.DEL, po.polyadd(po.polymulx(dp), zc * dp) / F.GAP)
    d = po.polyder(c)
    y = 0.0
    for _ in range(60):
        y -= po.polyval(y, d) / po.polyval(y, po.polyder(d))
    z0 = (B / Bc) ** (1 / F.BETA)
    return np.array([(y + zc) * z0, po.polyval(y, c) / (Bc / F.DEL)])


def prop(fun, x, cov, st):
    g = []
    for i in range(len(x)):
        a, b = x.copy(), x.copy()
        a[i] += st[i]
        b[i] -= st[i]
        g.append((fun(a) - fun(b)) / (2 * st[i]))
    g = np.array(g).T
    return np.sqrt(np.diag(g @ cov @ g.T))


def run(pts, deg0=7, degp=6, levels=("3", "4", "5", "7", "10"), ng=0, pri=1.0, coex_levels=None, coex_deg=2):
    D0 = FI.build(pts, models=["d655"], levels=levels, zsel=WIN0)[0]["d655"]
    Dp = FI.build(pts, models=["d655"], levels=levels, zsel=WINP)[0]["d655"]
    B, eB, cB, nB = coexist(pts, coex_levels or levels, coex_deg)
    q, cv, c2, nd, _ = fit(D0, 0.0, deg0, ng=ng, pri=pri)
    n0 = deg0 + 1
    x = np.concatenate([q[:n0], [B]])
    cx = np.zeros((n0 + 1, n0 + 1))
    cx[:n0, :n0] = cv[:n0, :n0]
    cx[n0, n0] = eB ** 2
    st = np.sqrt(np.diag(cx)) * 0.1
    ft = lambda v: taylor(v[:n0], v[n0])
    b, eb = ft(x), prop(ft, x, cx, st)
    Bc = q[0]
    z0 = (B / Bc) ** (1 / F.BETA)
    zc = 2.0 / z0
    qp, cp, c2p, ndp, _ = fit(Dp, zc, degp, ng=ng, pri=pri)
    n = degp + 1
    xp = np.concatenate([qp[:n], [B, Bc]])
    cxp = np.zeros((n + 2, n + 2))
    cxp[:n, :n] = cp[:n, :n]
    cxp[n, n], cxp[n + 1, n + 1] = eB ** 2, cv[0, 0]
    fp = lambda v: peak(v, n, zc, v[n], v[n + 1])
    k, ek = fp(xp), prop(fp, xp, cxp, np.sqrt(np.diag(cxp)) * 0.1)
    return dict(b=b, eb=eb, peak=k, epeak=ek, B=(B, eB), Bc=(Bc, np.sqrt(cv[0, 0])), chi2=(c2, D0.ndata), chi2p=(c2p, Dp.ndata), chi2B=(cB, nB), corr=q[n0:n0 + 6])


VARS = [("main: degree 7 and 6", {}), ("degree 6 and 5", dict(deg0=6, degp=5)), ("degree 8 and 7", dict(deg0=8, degp=7)), ("xi>=4", dict(levels=("4", "5", "7", "10"))),
        ("xi>=5", dict(levels=("5", "7", "10"), coex_deg=1)), ("free omega term", dict(ng=2)), ("priors / 3", dict(pri=1 / 3)), ("B with one correction term", dict(coex_deg=1))]


def main(pts, quiet=False):
    out = {}
    for lab, kw in VARS:
        r = run(pts, **kw)
        out[lab] = r
        if not quiet:
            print(f"{lab:28s} chi2 {r['chi2'][0]:.0f}/{r['chi2'][1]} data, {r['chi2p'][0]:.0f}/{r['chi2p'][1]}, B line {r['chi2B'][0]:.1f}/{r['chi2B'][1]} dof;"
                  f" B={r['B'][0]:.6f}({r['B'][1]:.6f}) Bc={r['Bc'][0]:.6f}({r['Bc'][1]:.6f})")
            print("      " + " ".join(f"b{k + 1}={a:+.6f}({e:.6f})" for k, (a, e) in enumerate(zip(r["b"], r["eb"]))) + f"  z_p={r['peak'][0]:.4f}({r['epeak'][0]:.4f}) ratio={r['peak'][1]:.5f}({r['epeak'][1]:.5f})", flush=True)
    return out


if __name__ == "__main__":
    pts = PO.pool(PO.merge([C.load(f) for f in C.FILES]))
    main(pts)
