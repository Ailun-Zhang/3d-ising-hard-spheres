"""Universal amplitude ratios at h -> 0 from LOCAL fits near the two ends of the scaling function (no global representation).

  low-T window  (h = 0+ and z <= zcut):   M = u_h' U^beta Q(y),        U = -u_t, y = u_h U^(-Delta), Q = q0 + q1 y + q2 y^2 + ...
  high-T window (h = 0  and z >= zcut):   M = u_h' u_t^beta y Q+(y^2),           y = u_h u_t^(-Delta), Q+ = p0 + p1 y^2 + ...
plus h (x0 + x1 t); u_t = t + a1 t^2 + a2 t^3, u_h = h (1 + c1 t + c2 t^2); separate correction parameters in the two windows.
  B = q0, C- = q1, C3- = 2 q2, C4- = 6 q3;   C+ = p0, C4+ = 6 p1, C6+ = 120 p2
  U2 = C+/C-,  v3 = -C3- B/(C-)^2,  R4m = C4- B^2/(C-)^3,  v4 = 3 v3^2 - R4m,  R4p = -C4+ B^2/(C+)^3,  r6 = 10 - C6+ C+/(C4+)^2
Data at D = 0.655: M, dM/dh, dM/dbeta (at h = 0+ also the third-order cumulants; optionally the fourth cumulant).

    python calculations/simulation/analysis/local_ends.py         1 min
"""
import numpy as np
from scipy.optimize import least_squares
import collect as C
import eosfit as F
import scaling_fit as FI
import globalfit as G
import points as P
import pool as PO
from eosfit import jconst, jmul, jpow, jpoly, POS
from local_taylor import PRI, KEY, prop

LOW = [z for z in P.ZGRID if z <= -2]
HIGH = [z for z in P.ZGRID if z >= 2.8]


def jets(t, h, side, q, c, g=()):
    T, H = jconst(t), jconst(h)
    T[POS[(1, 0)]] = 1
    H[POS[(0, 1)]] = 1
    T2 = jmul(T, T)
    ut = T + c[0] * T2 + c[3] * jmul(T2, T)
    fac = c[1] * T + c[4] * T2
    fac[0] = fac[0] + 1
    uh = jmul(H, fac)
    U = -ut if side == "low" else ut
    y = jmul(uh, jpow(U, -F.GAP)) * YS
    if side == "low":
        p = jpoly(q, y)
    else:
        p = jmul(y, jpoly(q, jmul(y, y)))
    M = jmul(jmul(fac, jpow(U, F.BETA)), p)
    if len(g):
        w = jmul(jpow(U, F.OMEGA * F.NU), jpoly(np.asarray(g, float), y if side == "low" else jmul(y, y)))
        w[0] = w[0] + 1
        M = jmul(M, w)
    bg = c[5] * T
    bg[0] = bg[0] + c[2]
    return M + jmul(H, bg)


YS = 1 / 23.0            # y is measured in units in which it is close to (+-z)^(-Delta)


def data(pts, side, zcut, levels, c4=False, ext=0):
    zs = [z for z in (LOW if side == "low" else HIGH) if (z <= zcut if side == "low" else z >= zcut)]
    names = {P.zname(z) for z in zs}
    rows = []
    for tag, p in pts.items():
        mo, zn, lev, L = FI.split_tag(tag)
        if mo != "d655" or zn not in names or lev not in levels or (lev in P.LEVELS and L != P.LEVELS[lev][1]):
            continue
        nm = FI.names_for(mo, zn, p.h, p.absflag, "std") + (["chi4"] if c4 and p.h == 0 and p.absflag else [])
        if ext and p.h > 0 and side == "low":                 # higher cumulants at the finite-field points as well
            nm = nm + ["chi3", "mme", "mee"] + (["chi4"] if ext > 1 else [])
        v, c, n = p.table(nm)
        f = FI.fse_factor(tag, nm)                            # 1 unless the finite-size correction is switched on for the main fit
        v, c = v / f, c / np.outer(f, f)
        rows.append((tag, FI.MO.MODELS[mo]["bc"] - p.beta, p.h, nm, v, c * (n - 1) / (n - len(nm) - 2)))
    return G.Data(rows)


def fit(D, side, deg, ng=0, wg=0.01, pri=1.0):
    n = deg + 1

    def fun(x):
        with np.errstate(all="ignore"):
            z = D.resid(jets(D.t, D.h, side, x[:n], x[n:n + 6], x[n + 6:]))
        z = np.concatenate([z, [v / (PRI[k] * pri) for v, k in zip(x[n:n + 6], KEY)], x[n + 6:] / wg])
        return np.where(np.isfinite(z), z, 1e6)
    x = np.zeros(n + 6 + ng)
    x[:2] = (1.99, 0.03 * 23) if side == "low" else (0.143 * 23, 0)
    s = least_squares(fun, x, jac="3-point", method="trf", x_scale="jac", ftol=1e-13, xtol=1e-13, gtol=1e-13, max_nfev=400)
    J = s.jac
    sc = np.sqrt((J * J).sum(0))
    cov = np.linalg.inv((J / sc).T @ (J / sc)) / np.outer(sc, sc)
    return s.x, cov, 2 * s.cost


def low_amp(q):
    B, Cm, C3, C4 = q[0], q[1] * YS, 2 * q[2] * YS ** 2, 6 * q[3] * YS ** 3
    v3, R4 = -C3 * B / Cm ** 2, C4 * B * B / Cm ** 3
    return np.array([B, Cm, v3, R4, 3 * v3 ** 2 - R4])


def high_amp(p, B):
    Cp, C4, C6 = p[0] * YS, 6 * p[1] * YS ** 3, 120 * p[2] * YS ** 5
    return np.array([Cp, -C4 * B * B / Cp ** 3, 10 - C6 * Cp / C4 ** 2])


ALL = ("3", "4", "5", "7", "10")
VARS = [("main", {}), ("low: one degree more", dict(dl=6)), ("low: one degree less", dict(dl=4)), ("low: z<=-5", dict(zl=-5, dl=5)), ("low: z<=-6", dict(zl=-6, dl=4)), ("low: z<=-3.2", dict(zl=-3.2, dl=7)),
        ("high: one degree more", dict(dh=5)), ("high: z>=5.5", dict(zh=5.5, dh=3)), ("high: z>=3.4", dict(zh=3.4, dh=6)),
        ("free omega term", dict(ng=2)), ("priors / 3", dict(pri=1 / 3)), ("with 4th cumulant at h=0+", dict(c4=True)), ("all cumulants, low side", dict(c4=True, ext=2)), ("same, degree 6", dict(c4=True, ext=2, dl=6)), ("same, z<=-3.2, deg 7", dict(c4=True, ext=2, dl=7, zl=-3.2)),
        ("xi>=4", dict(levels=ALL[1:])), ("xi>=5", dict(levels=ALL[2:]))]
NM = ["U2", "v3", "R4m", "v4", "R4p", "r6", "B", "Cm", "Cp"]


def run(pts, zl=-4, dl=5, zh=4.2, dh=4, levels=ALL, ng=0, pri=1.0, c4=False, ext=0):
    Dl, Dh = data(pts, "low", zl, levels, c4, ext), data(pts, "high", zh, levels)
    ql, cl, xl = fit(Dl, "low", dl, ng, pri=pri)
    qh, ch, xh = fit(Dh, "high", dh, ng, pri=pri)
    nl, nh = 4, 3
    x = np.concatenate([ql[:nl], qh[:nh]])
    cv = np.zeros((nl + nh, nl + nh))
    cv[:nl, :nl], cv[nl:, nl:] = cl[:nl, :nl], ch[:nh, :nh]

    def f(x):
        a = low_amp(x[:nl])
        b = high_amp(x[nl:], a[0])
        return np.array([b[0] / a[1], a[2], a[3], a[4], b[1], b[2], a[0], a[1], b[0]])
    v = f(x)
    e = prop(f, x, cv, 0.05 * np.sqrt(np.diag(cv)))
    return dict(v=v, e=e, chi2l=(xl, Dl.ndata, dl + 7), chi2h=(xh, Dh.ndata, dh + 7), ql=ql, qh=qh)


def main(pts, quiet=False, variants=VARS):
    out = {}
    for lab, kw in variants:
        r = run(pts, **kw)
        out[lab] = r
        if not quiet:
            print(f"{lab:26s} chi2 low {r['chi2l'][0]:.0f}/{r['chi2l'][1]}-{r['chi2l'][2]} high {r['chi2h'][0]:.0f}/{r['chi2h'][1]}-{r['chi2h'][2]}  "
                  + " ".join(f"{k}={a:.5g}({b:.2g})" for k, a, b in zip(NM, r["v"], r["e"])), flush=True)
    return out


if __name__ == "__main__":
    pts = PO.pool(PO.merge([C.load(f) for f in C.FILES]))
    s, tg = FI.build(pts, models=["d655"])
    J, f = FI.joint(s)
    n = F.norms(f["p"][:f["nr"]])
    d = G.derived_err(f, NM)
    print("global (D=0.655 alone)     " + " ".join(f"{k}={a:.6g}({b:.2g})" for k, (a, b) in d.items()))
    main(pts)
