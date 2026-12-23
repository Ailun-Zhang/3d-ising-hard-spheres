"""Finite-size effect of the cumulants in the ordered phase from the exact one-particle contribution.

A particle of mass m that winds once around a periodic direction of length r changes W = ln Z/V by (m r + 1) e^(-m r)/(4 pi r^3) per image:

    W_L - W = 3 q(L)/(2 pi L^3) + 6 q(r2)/(2 pi r2^3) + 4 q(r3)/(2 pi r3^3),   q(r) = (m r + 1) e^(-m r),   r2 = 2^(1/2) L,   r3 = 3^(1/2) L.

The amplitude is fixed; only the mass m(t, h) enters, m = mu R^nu in the parametric coordinates of the main fit.  mu is fitted to the lattices
L = 36 ... 80 at xi = 4, T < Tc.  All cumulants and mixed derivatives follow by differentiation.

    python calculations/simulation/analysis/finite_size.py          the fit of mu and the effect against the measured lattices
"""
import importlib.util
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

import eosfit as F
import models as MO
import points as P

_spec = importlib.util.spec_from_file_location("eosfit_order4", Path(__file__).resolve().parent / "eosfit.py")
F4 = importlib.util.module_from_spec(_spec)                              # Taylor series to fourth order in (t, h): one order more than eosfit, for dW
F4.SERIES_ORDER = 4
_spec.loader.exec_module(F4)

OB = ["m", "chi", "chi3", "chi4"]
LINES = ("zminf", "z-10.00", "z-04.00", "z-02.00")
METRIC = {"d655": (1.0, 1.0), "d115": (1.02617, 0.91909), "isng": (1.273, 1.2812)}        # metric factors of t and h, from the main fit


def _exp_minus(y):
    d = -y.copy()
    d[0] = 0
    r = F4.jconst(np.ones_like(y[0]))
    term = F4.jconst(np.ones_like(y[0]))
    for k in range(1, F4.ORD + 1):
        term = F4.jmul(term, d) / k
        r = r + term
    return r * np.exp(-y[0])


def mass(t, h, ln_mu, lt=1.0, lh=1.0):
    t, h = np.atleast_1d(np.asarray(t, float)), np.atleast_1d(np.asarray(h, float))
    T, H = F4.jconst(lt * t), F4.jconst(lh * h)
    T[F4.POS[(1, 0)]] = lt
    H[F4.POS[(0, 1)]] = lh
    R, _ = F4.jinvert(T, H)
    return np.exp(ln_mu) * F4.jpow(R, F.NU)


def shift(t, h, L, ln_mu, lt=1.0, lh=1.0):
    """finite-size shift of the jet of M (order 3, conventions of eosfit), of the energy and of the specific heat"""
    m = mass(t, h, ln_mu, lt, lh)
    L = np.atleast_1d(np.asarray(L, float))
    W = 0.0
    for images, factor in ((3, 1.0), (6, 2 ** 0.5), (4, 3 ** 0.5)):
        r = factor * L
        y = m * r
        y1 = y.copy()
        y1[0] = y1[0] + 1
        W = W + images / (2 * np.pi * r ** 3) * F4.jmul(y1, _exp_minus(y))
    o = np.zeros((F.NJ,) + W.shape[1:])
    for (i, j), k in F.POS.items():
        o[k] = (j + 1) * W[F4.POS[(i, j + 1)]]
    return o, -W[F4.POS[(1, 0)]], 2 * W[F4.POS[(2, 0)]]


def one_phase(data):
    """the data without the runs at h = 0+, xi = 4 whose magnetisation changed sign"""
    runs = len(data["hdr"])
    negative = np.bincount(data["idx"], weights=data["rec"][:, 34], minlength=runs)
    total = np.bincount(data["idx"], weights=data["rec"][:, 0], minlength=runs)
    drop = np.array(["zminf_x4" in h["tag"] for h in data["hdr"]]) & (negative > 0) & (negative < total)
    new, keep = np.cumsum(~drop) - 1, ~drop[data["idx"]]
    return dict(hdr=[h for h, x in zip(data["hdr"], drop) if not x], rec=data["rec"][keep], idx=new[data["idx"][keep]], bad=data["bad"])


def calibration_points(data):
    """lattices of different size at xi = 4"""
    import pool as PO
    pts = PO.pool(one_phase(data), lambda tag: "_x4_L" in tag and tag.startswith("z"))
    out = []
    for zn in LINES:
        for L in (36, 44, 56, 80):
            p = pts.get(f"{zn}_x4_L{L}")
            if p is not None:
                v, c, n = p.table(OB)
                out.append((zn, L, MO.MODELS["d655"]["bc"] - p.beta, p.h, v, np.linalg.inv(np.linalg.cholesky(c))))
    return out


def calibrate(data):
    """ln mu, its error, chi^2 and degrees of freedom; on each line the values for infinite volume are free"""
    D = calibration_points(data)
    lines = sorted({d[0] for d in D}, key=LINES.index)
    t, h, L = (np.array([d[i] for d in D], float) for i in (2, 3, 1))
    ref = {zn: next(d[4] for d in D if d[0] == zn and d[1] == 56) for zn in lines}

    def res(p):
        o = shift(t, h, L, p[0])[0]
        s = np.array([F.predict(o, k) for k in OB]).T
        return np.concatenate([d[5] @ (d[4] - ref[d[0]] * p[1 + 4 * lines.index(d[0]):5 + 4 * lines.index(d[0])] - s[i]) for i, d in enumerate(D)])
    p0 = np.concatenate([[0.55], np.ones(4 * len(lines))])
    s = least_squares(res, p0, x_scale=np.concatenate([[0.01], np.full(4 * len(lines), 1e-3)]), xtol=1e-14, ftol=1e-14, gtol=1e-14)
    cov = np.linalg.inv(s.jac.T @ s.jac)
    return s.x[0], cov[0, 0] ** 0.5, 2 * s.cost, 4 * len(D) - len(p0), D, s.x


def factors(pts, ln_mu):
    """tag -> {observable: value(L)/value(infinity)} for T < Tc, z <= -2 and h = 0+"""
    from scaling_fit import split_tag
    import pool as PO
    out = {}
    for tag, p in pts.items():
        mo, zn, lev, L = split_tag(tag)
        if not (zn == P.zname(-np.inf) or (zn.startswith("z-") and float(zn[1:]) <= -2)):
            continue
        names = [k for k in F.OBS if k in PO.LOC]
        v = p.table(names)[0]
        o = shift(MO.MODELS[mo]["bc"] - p.beta, p.h, L, ln_mu, *METRIC[mo])[0]
        out[tag] = {k: float(a / (a - F.predict(o, k)[0])) for k, a in zip(names, v)}
    return out


if __name__ == "__main__":
    import collect as C
    import pool as PO
    ln_mu, e, c2, nd, D, p = calibrate(PO.merge([C.load(f) for f in C.FILES]))
    print(f"ln mu = {ln_mu:.4f}({e:.4f}), chi^2 = {c2:.1f} for {nd} degrees of freedom")
    d = next(d for d in D if d[0] == "zminf")
    print(f"correlation length 1/m at h = 0+, xi = 4: {float(1 / mass(d[2], d[3], ln_mu)[0][0]):.3f}")
    lines = sorted({d[0] for d in D}, key=LINES.index)
    print("relative finite-size effect in units of 1e-4, formula and measured (error)")
    for zn, L, t, h, v, W in D:
        inf = next(x[4] for x in D if x[0] == zn and x[1] == 56) * p[1 + 4 * lines.index(zn):5 + 4 * lines.index(zn)]
        s = shift(t, h, L, ln_mu)[0]
        err = np.sqrt(np.diag(np.linalg.inv(W.T @ W)))
        print(f"  {zn:8s} L = {L}: " + "  ".join(f"{k} {F.predict(s, k)[0] / a * 1e4:+8.2f} {(b / a - 1) * 1e4:+8.1f}({c / abs(a) * 1e4:.1f})" for k, a, b, c in zip(OB, inf, v, err)))
