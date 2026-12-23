"""Four separate local expansions with ONE common set of correction parameters (no global representation of f).

  low  : z <= -4 and h=0+ (t<0):  polynomial in y = u_h |u_t|^(-Delta)               -> B, C-, C3-, C4-
  high : z >= 4.2 and h=0 (t>0):  odd polynomial in y                                 -> C+, C4+, C6+
  zero : |z| < 0.81:              polynomial in u_t u_h^(-1/Delta)                    -> Bc, b1, b2, b3, b4
  peak : 1.2 <= z <= 2.8:         polynomial about z = 2                              -> z_p, chi_max/chi(t=0)
Common: a1, c1, x0, a2, c2, x1 (nonlinear scaling fields and analytic background are properties of the lattice model).
Data D = 0.655; low window with all cumulants up to 4th order.

    python calculations/simulation/analysis/local_all.py          4 min
"""
import numpy as np
from scipy.optimize import least_squares
import collect as C
import eosfit as F
import scaling_fit as FI
import local_ends as LE
import local_taylor as LT
import pool as PO

NM = ["Rchi", "U2", "v3", "R4m", "v4", "R4p", "r6", "b1", "b2", "b3", "b4", "z_p", "chi_max/chi(t=0)", "B", "Bc", "Cp", "Cm"]
ZC = 2.0 / 7.4163


def build(pts, levels=LE.ALL, zl=-4, zh=4.2, ext=2, c4=True):
    return dict(low=LE.data(pts, "low", zl, levels, c4, ext), high=LE.data(pts, "high", zh, levels),
                zero=FI.build(pts, models=["d655"], levels=levels, zsel=LT.WIN0)[0]["d655"], peak=FI.build(pts, models=["d655"], levels=levels, zsel=LT.WINP)[0]["d655"])


def fit(W, deg=(6, 4, 7, 6), ng=0, wg=0.01, pri=1.0):
    n = [d + 1 for d in deg]
    k = np.cumsum([0] + n)
    names = ["low", "high", "zero", "peak"]
    nc = 6

    def jet(w, i, x):
        D, q, c = W[w], x[k[i]:k[i + 1]], x[k[4]:k[4] + nc]
        g = x[k[4] + nc + i * ng:k[4] + nc + (i + 1) * ng]
        if i < 2:
            return LE.jets(D.t, D.h, w, q, c, g)
        return LT.jets(D.t, D.h, 0.0 if i == 2 else ZC, q, c, g)

    def fun(x):
        with np.errstate(all="ignore"):
            z = [W[w].resid(jet(w, i, x)) for i, w in enumerate(names)]
        z = np.concatenate(z + [np.array([v / (LT.PRI[a] * pri) for v, a in zip(x[k[4]:k[4] + nc], LT.KEY)]), x[k[4] + nc:] / wg])
        return np.where(np.isfinite(z), z, 1e6)
    # start: separate fits
    x = np.zeros(k[4] + nc + 4 * ng)
    q, _, _ = LE.fit(W["low"], "low", deg[0])
    x[k[0]:k[1]], c0 = q[:n[0]], q[n[0]:n[0] + nc]
    q, _, _ = LE.fit(W["high"], "high", deg[1])
    x[k[1]:k[2]] = q[:n[1]]
    x[k[2]:k[3]] = LT.fit(W["zero"], 0.0, deg[2])[0][:n[2]]
    x[k[3]:k[4]] = LT.fit(W["peak"], ZC, deg[3])[0][:n[3]]
    x[k[4]:k[4] + nc] = c0
    s = least_squares(fun, x, jac="3-point", method="trf", x_scale="jac", ftol=1e-13, xtol=1e-13, gtol=1e-13, max_nfev=100)
    J = s.jac
    sc = np.sqrt((J * J).sum(0))
    cov = np.linalg.inv((J / sc).T @ (J / sc)) / np.outer(sc, sc)
    r = fun(s.x)
    chi, i0 = {}, 0
    for w in names:
        m = W[w].ndata
        chi[w] = (float((r[i0:i0 + m] ** 2).sum()), m)
        i0 += m

    def obs(x):
        a = LE.low_amp(x[k[0]:k[0] + 4])
        h = LE.high_amp(x[k[1]:k[1] + 3], a[0])
        p = x[k[2]:k[3]]
        Bc = p[0]
        b = LT.taylor(p, a[0])
        m = LT.peak(x[k[3]:k[4]], n[3], ZC, a[0], Bc)
        return np.array([h[0] * a[0] ** (F.DEL - 1) * Bc ** (-F.DEL), h[0] / a[1], a[2], a[3], a[4], h[1], h[2], b[0], b[1], b[2], b[3], m[0], m[1], a[0], Bc, h[0], a[1]])
    v = obs(s.x)
    e = LT.prop(obs, s.x, cov, 0.05 * np.sqrt(np.diag(cov)))
    ce = np.sqrt(np.diag(cov))[k[4]:k[4] + nc]
    return dict(v=v, e=e, chi=chi, chi2=2 * s.cost, npar=len(x), corr=dict(zip(LT.KEY, zip(s.x[k[4]:k[4] + nc], ce))))


VARS = [("main", {}, {}), ("one degree less everywhere", {}, dict(deg=(5, 3, 6, 5))), ("one degree more everywhere", {}, dict(deg=(7, 5, 8, 7))), ("ends: |z|>=5", dict(zl=-5, zh=5.5), dict(deg=(5, 3, 7, 6))),
        ("ends: z<=-3.2, z>=3.4", dict(zl=-3.2, zh=3.4), dict(deg=(7, 6, 7, 6))), ("low side without 4th cumulants", dict(ext=1, c4=False), {}), ("free omega terms", {}, dict(ng=1)), ("priors / 3", {}, dict(pri=1 / 3)),
        ("xi>=4", dict(levels=LE.ALL[1:]), {}), ("xi>=5", dict(levels=LE.ALL[2:]), {})]


def main(pts, quiet=False, variants=VARS):
    out = {}
    for lab, bk, fk in variants:
        try:
            r = fit(build(pts, **bk), **fk)
        except Exception as ex:
            print(lab, "FAILED", repr(ex)[:200])
            continue
        out[lab] = r
        if not quiet:
            print(f"{lab:30s} chi2 {r['chi2']:.0f} for {sum(m for _, m in r['chi'].values())}-{r['npar']} (" + " ".join(f"{w}:{a:.0f}/{m}" for w, (a, m) in r["chi"].items()) + ")")
            print("      " + " ".join(f"{a}={v:.6g}({e:.2g})" for a, v, e in zip(NM, r["v"], r["e"])))
            print("      corrections " + " ".join(f"{a}={v:.4g}({e:.2g})" for a, (v, e) in r["corr"].items()), flush=True)
    return out


if __name__ == "__main__":
    pts = PO.pool(PO.merge([C.load(f) for f in C.FILES]))
    main(pts)
