"""Simulation points on lines of fixed scaling variable z = z0 t h^(-1/Delta), t = beta_c - beta.

The linear parametric model is used ONLY to choose where to simulate (it converts a target z and a target correlation
length into (t, h)); it plays no role in the analysis.  Non-universal constants are rough values from short preliminary runs.
"""
import numpy as np
from scipy.optimize import brentq

BC, D0 = 0.387721735, 0.655
DSIG, DEPS = 0.518148806, 1.41262528
BETA = DSIG / (3 - DEPS)
DELTA = (3 - DSIG) / DSIG
GAP = BETA * DELTA
NU = 1 / (3 - DEPS)
GAMMA = GAP - BETA
B0, BC0, CP0 = 1.99, 1.033, 0.1425
Z0 = (B0 / BC0) ** (1 / BETA)
b2 = (DELTA - 3) / ((DELTA - 1) * (1 - 2 * BETA))
m0 = B0 * (b2 - 1) ** BETA
ah = m0 / CP0
XI0 = 0.225                       # xi ~ XI0 * R^(-nu), nearly independent of theta

ZGRID = [-np.inf, -25, -15, -10, -7.5, -6, -5, -4, -3.2, -2.5, -2, -1.5, -1.1, -0.8, -0.5, -0.25, 0, 0.2, 0.4, 0.6, 0.8,
         1.0, 1.2, 1.4, 1.7, 2.0, 2.4, 2.8, 3.4, 4.2, 5.5, 7.5, 10, 15, np.inf]
LEVELS = {"3": (3.0, 44), "4": (4.0, 56), "5": (5.2, 72), "7": (7.0, 96), "10": (10.0, 128)}


def th_of_z(z):
    if z == -np.inf:
        return 1.0
    if z == np.inf:
        return 0.0
    f = lambda th: Z0 * (1 - b2 * th * th) / (ah * th * (1 - th * th)) ** (1 / GAP) - z
    return brentq(f, 1e-9, 1 - 1e-13, xtol=1e-15)


def point(z, xi):
    th = th_of_z(z)
    R = (XI0 / xi) ** (1 / NU)
    t = R * (1 - b2 * th * th)
    h = ah * R ** GAP * th * (1 - th * th)
    if z == 0:
        t = 0.0
    if np.isinf(z):
        h = 0.0
    return float(f"{t:.7g}"), float(f"{h:.7g}"), th


def zname(z):
    return "zminf" if z == -np.inf else "zpinf" if z == np.inf else f"z{z:+06.2f}"


def setup(z, lev, L=None):
    xi, L0 = LEVELS[lev]
    t, h, th = point(z, xi)
    L = L or L0
    if z <= -2:
        nl, nc = 5, -20
    elif z <= 0.9:
        nl, nc = (5, 5) if xi > 6 else (5, 20)
    else:
        nl, nc = 5, 5
    return dict(id=f"{zname(z)}_x{lev}_L{L}", z=z, lev=lev, xi=xi, t=t, h=h, beta=BC - t, L=L, nl=nl, nc=nc,
                ntherm=int(max(1000, 60 * xi * xi)), absflag=int(z == -np.inf), theta=th)


def all_points():
    pts = [setup(z, lev) for z in ZGRID for lev in LEVELS]
    for z in (-np.inf, 0, 2.0, np.inf):
        for L in (28, 36, 44, 80):
            pts.append(setup(z, "4", L))
    return pts


if __name__ == "__main__":
    P = all_points()
    for p in P:
        V = p["L"] ** 3
        M = m0 * (XI0 / p["xi"]) ** (BETA / NU) * p["theta"]
        print(f"{p['id']:22s} t={p['t']:+.7f} h={p['h']:.6e} L={p['L']} nl={p['nl']} nc={p['nc']} 2MhV={2 * M * p['h'] * V:.3g}")
    print(len(P))
