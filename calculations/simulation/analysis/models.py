"""The three lattice models and their simulation points (rough non-universal amplitudes, used only to choose points)."""
import numpy as np
import points as P

MODELS = {
    # name: D, beta_c, rough amplitudes B, Bc, C+ in t = beta_c - beta, and xi ~ XI0 R^(-nu)
    "d655": dict(D=0.655, bc=0.387721735, B=P.B0, Bc=P.BC0, Cp=P.CP0, xi0=P.XI0),
    "d115": dict(D=1.15, bc=0.4756110, B=1.87, Bc=0.9524, Cp=0.122, xi0=0.2222),       # beta_c: Table VI of 1004.4486
    "isng": dict(D=-40.0, bc=0.221654626, B=2.70, Bc=1.39, Cp=0.1715, xi0=0.192),       # beta_c: 1806.03558 (spin 1/2)
}
LEV = dict(P.LEVELS, **{"14": (14.0, 184)})
Z2 = [-np.inf, -7.5, -4, -2, -0.8, 0, 0.8, 1.7, 2.8, 5.5, np.inf]


def point(model, z, xi):
    m = MODELS[model]
    z0 = (m["B"] / m["Bc"]) ** (1 / P.BETA)
    amp = m["B"] * (P.b2 - 1) ** P.BETA
    ah = amp / m["Cp"]
    if np.isinf(z):
        th = 1.0 if z < 0 else 0.0
    else:
        from scipy.optimize import brentq
        th = brentq(lambda x: z0 * (1 - P.b2 * x * x) / (ah * x * (1 - x * x)) ** (1 / P.GAP) - z, 1e-9, 1 - 1e-13, xtol=1e-15)
    R = (m["xi0"] / xi) ** (1 / P.NU)
    t = 0.0 if z == 0 else R * (1 - P.b2 * th * th)
    h = 0.0 if np.isinf(z) else ah * R ** P.GAP * th * (1 - th * th)
    return float(f"{t:.7g}"), float(f"{h:.7g}")


def setup(model, z, lev):
    if model == "d655" and lev in P.LEVELS:
        p = P.setup(z, lev)
        p["model"], p["D"] = model, 0.655
        return p
    xi, L = LEV[lev]
    t, h = P.point(z, xi)[:2] if model == "d655" else point(model, z, xi)
    q = P.setup(z, lev if lev in P.LEVELS else "10")
    pre = "" if model == "d655" else model + "_"
    q.update(t=t, h=h, beta=MODELS[model]["bc"] - t, model=model, D=MODELS[model]["D"], id=f"{pre}{P.zname(z)}_x{lev}_L{L}", xi=xi, lev=lev, L=L,
             ntherm=int(max(1000, 60 * xi * xi)))
    return q


if __name__ == "__main__":
    for mo in ("d115", "isng"):
        for z in Z2:
            q = setup(mo, z, "5")
            print(q["id"], q["t"], q["h"], q["nl"], q["nc"])
