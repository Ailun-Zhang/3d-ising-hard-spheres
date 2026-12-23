"""Global scaling fit of the magnetisation M(t,h) and its derivatives, with analytic corrections to scaling.

Input: critical exponents only.  The scaling function is NOT assumed: it is written as
        M_s = m0 R^beta theta rho(theta),   t = R (1 - b2 theta^2),   h = ah R^Delta theta (1 - theta^2),
with fixed numbers b2, ah, m0 (a choice of coordinates) and a free even polynomial rho(theta) = sum r_n T_n(2 theta^2-1).
Any scaling function that is analytic on the critical isotherm, odd in h above T_c and has integer powers of
h/|t|^Delta at coexistence can be written like this, so rho is a generic smooth interpolation, not a model.
Corrections: nonlinear scaling fields and analytic background,
        u_t = t + a1 t^2 + a2 t^3 + b1 h^2,        u_h = h (1 + c1 t + c2 t^2 + e1 h^2),
        M   = du_h/dh * M_s(u_t,u_h) + du_t/dh * E_s(u_t,u_h) + h (x0 + x1 t + x2 t^2),
E_s = dF_s/du_t follows from M_s by the Maxwell relation (exact recursion for polynomials).
Derivatives are propagated with truncated bivariate Taylor series (total order 3) in (dt, dh).
"""
import numpy as np
from numpy.polynomial import chebyshev as Ch

DSIG, DEPS = 0.518148806, 1.41262528
BETA = DSIG / (3 - DEPS)
DEL = (3 - DSIG) / DSIG
GAP = BETA * DEL
GAM = GAP - BETA
NU = 1 / (3 - DEPS)
ALF = 2 - 3 * NU
OMEGA = 0.82968
BC = 0.387721735
b2 = (DEL - 3) / ((DEL - 1) * (1 - 2 * BETA))
m0 = 1.99 * (b2 - 1) ** BETA
ah = m0 / 0.1425

# ---------------------------------------------------------------- jets: c[k] = coefficient of dt^i dh^j, (i,j)=IDX[k]
ORD = globals().get("SERIES_ORDER", 3)              # finite_size.py loads a second copy of this module with order 4
IDX = [(i, j) for s in range(ORD + 1) for i in range(s, -1, -1) for j in [s - i]]
POS = {ij: k for k, ij in enumerate(IDX)}
MUL = [(a, b, POS[(IDX[a][0] + IDX[b][0], IDX[a][1] + IDX[b][1])]) for a in range(len(IDX)) for b in range(len(IDX))
       if sum(IDX[a]) + sum(IDX[b]) <= ORD]
NJ = len(IDX)


def jconst(x):
    c = np.zeros((NJ,) + np.shape(x))
    c[0] = x
    return c


def jmul(a, b):
    c = np.zeros(np.broadcast(a, b).shape)
    for i, j, k in MUL:
        c[k] += a[i] * b[j]
    return c


def jpow(a, p):
    """a^p for a[0] > 0"""
    u = a / a[0]
    u = u.copy()
    u[0] = 0
    r = jconst(np.ones_like(a[0]))
    term = jconst(np.ones_like(a[0]))
    f = 1.0
    for k in range(1, ORD + 1):
        term = jmul(term, u)
        f *= (p - k + 1) / k
        r = r + f * term
    return r * a[0] ** p


def jpoly(coef, x):
    """polynomial with coefficients coef (ascending) of the jet x"""
    r = jconst(np.full(x[0].shape, coef[-1]))
    for c in coef[-2::-1]:
        r = jmul(r, x)
        r[0] += c
    return r


# ---------------------------------------------------------------- scalar inversion (t,h) -> (R,theta)
def invert(t, h):
    t, h = np.broadcast_arrays(np.asarray(t, float), np.asarray(h, float))
    lo, hi = np.zeros_like(t), np.ones_like(t)
    pos = h > 0
    hh = np.where(pos, h / ah, 1.0)
    z = t * hh ** (-1 / GAP)
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        f = (1 - b2 * mid ** 2) - z * (mid * (1 - mid ** 2)) ** (1 / GAP)
        lo, hi = np.where(f > 0, mid, lo), np.where(f > 0, hi, mid)
    th = 0.5 * (lo + hi)
    th = np.where(pos, th, np.where(t > 0, 0.0, 1.0))
    d = 1 - b2 * th ** 2
    with np.errstate(divide="ignore", invalid="ignore"):
        Rt = t / d
        Rh = (hh / (th * (1 - th ** 2))) ** (1 / GAP)
    R = np.where(np.abs(d) > 0.15, Rt, Rh)
    R = np.where(pos, R, np.abs(t) / np.abs(d))
    return R, th


def jinvert(ut, uh):
    """jets of (R,theta) from jets of (u_t,u_h); works at theta=0 and theta=1 too (analytic continuation)"""
    R0, th0 = invert(ut[0], uh[0])
    R, th = jconst(R0), jconst(th0)
    J11, J12 = 1 - b2 * th0 ** 2, -2 * b2 * R0 * th0
    J21, J22 = ah * GAP * R0 ** (GAP - 1) * th0 * (1 - th0 ** 2), ah * R0 ** GAP * (1 - 3 * th0 ** 2)
    det = J11 * J22 - J12 * J21
    for _ in range(ORD + 2):
        t2 = jmul(th, th)
        F1 = jmul(R, jconst(np.ones_like(R0)) - b2 * t2) - ut
        F2 = ah * jmul(jpow(R, GAP), th - jmul(t2, th)) - uh
        R = R - (J22 * F1 - J12 * F2) / det
        th = th - (-J21 * F1 + J11 * F2) / det
    return R, th


def cheb_to_x(r):
    """sum r_n T_n(2x-1) -> ascending power coefficients in x = theta^2"""
    p = Ch.cheb2poly(np.asarray(r, float))
    out = np.zeros(len(p))
    out[0] = p[-1]
    for c in p[-2::-1]:
        new = np.zeros(len(p))
        new -= out
        new[1:] += 2 * out[:-1]
        new[0] += c
        out = new
    return out


def energy_coef(px):
    """e(theta) = sum_k e_k theta^(2k) with E_s = R^(1-alpha) e(theta), for M_s = m0 R^beta theta rho, rho = sum px_k theta^(2k)"""
    n = len(px)
    m = np.zeros(2 * n + 6)
    m[1:2 * n:2] = m0 * np.asarray(px)
    l = np.zeros(2 * n + 6)
    l[1], l[3] = 1, -1
    P = np.polynomial.polynomial
    rhs = ah * P.polysub(BETA * P.polymul(m, P.polyder(l)), GAP * P.polymul(P.polyder(m), l))
    K = n                                  # highest power theta^(2K+1) of rhs is 2n+1
    e = np.zeros(K + 2)
    for k in range(K, -1, -1):
        r = rhs[2 * k + 1] if 2 * k + 1 < len(rhs) else 0.0
        e[k] = (r - (2 * k + 2) * e[k + 1]) / (2 * b2 * (1 - ALF - k))
    return e[:K + 1]


# ---------------------------------------------------------------- representation of rho: Chebyshev polynomial or quintic B-spline
BASIS = "cheb"


def set_map(b2_new=None, basis=None):
    """change the coordinate map (b2) or the basis; used for systematic checks only"""
    global b2, m0, BASIS
    if b2_new:
        b2 = b2_new
        m0 = 1.99 * (b2 - 1) ** BETA
        globals()["ah"] = m0 / 0.1425
    if basis:
        BASIS = basis


def _spline(r):
    from scipy.interpolate import BSpline
    n, k = len(r), 5
    inner = np.linspace(-1, 1, n - k + 1)
    kn = np.concatenate([[-1] * k, inner, [1] * k])
    return BSpline(kn, np.asarray(r, float), k)


def rho_derivs(r, y):
    """rho and its first ORD Taylor coefficients in y = 2 theta^2 - 1"""
    out, f = [], 1.0
    if BASIS == "cheb":
        c = np.asarray(r, float)
        for k in range(ORD + 1):
            out.append(Ch.chebval(y, c) / f)
            c = Ch.chebder(c)
            f *= k + 1
    else:
        s = _spline(r)
        for k in range(ORD + 1):
            out.append(s(y, nu=k) / f if k else s(y))
            f *= k + 1
    return out


def jrho(r, x):
    """jet of rho for the jet x = theta^2"""
    y = 2 * x
    d = y.copy()
    d[0] = 0
    c = rho_derivs(r, y[0] - 1)
    out = jconst(c[0])
    p = d
    for k in range(1, ORD + 1):
        out = out + c[k] * p
        if k < ORD:
            p = jmul(p, d)
    return out


def power_coef(r):
    """ascending coefficients in theta^2 (exact for the polynomial basis; a degree-14 interpolation for the spline; only
    used in the tiny b1 term)"""
    if BASIS == "cheb":
        return cheb_to_x(r)
    yk = np.cos(np.pi * (np.arange(15) + 0.5) / 15)
    return cheb_to_x(Ch.chebfit(yk, _spline(r)(yk), 14))


# ---------------------------------------------------------------- model
CORR = ["a1", "c1", "x0", "a2", "c2", "x1", "b1", "e1", "a3", "c3", "x2", "lt", "lh", "bc", "g0", "g1", "g2", "g3", "g4"]


def model_jet(t, h, r, corr):
    """jet of M at the points (t,h); r = Chebyshev coefficients of rho; corr = dict of correction parameters"""
    g = lambda k: corr.get(k, 0.0)
    t, h = np.asarray(t, float), np.asarray(h, float)
    T, Hh = jconst(t + g("bc")), jconst(h)             # bc: shift of beta_c
    T[POS[(1, 0)]] = 1
    Hh[POS[(0, 1)]] = 1
    T2 = jmul(T, T)
    T3 = jmul(T2, T)
    H2 = jmul(Hh, Hh)
    ut = (1 + g("lt")) * (T + g("a1") * T2 + g("a2") * T3 + g("a3") * jmul(T2, T2) + g("b1") * H2)
    fac = g("c1") * T + g("c2") * T2 + g("c3") * T3
    fac[0] = fac[0] + 1
    uh = (1 + g("lh")) * jmul(Hh, fac + g("e1") * H2)
    dh = (1 + g("lh")) * (fac + 3 * g("e1") * H2)
    R, th = jinvert(ut, uh)
    x = jmul(th, th)
    rho = jrho(r, x)
    gc = [g("g%d" % k) for k in range(5)]
    if any(gc):                                            # residual leading correction g(theta) R^(omega nu)
        gg = jpoly(gc, x)
        rho = jmul(rho, jconst(np.ones_like(t)) + jmul(gg, jpow(R, OMEGA * NU)))
    Ms = m0 * jmul(jpow(R, BETA), jmul(th, rho))
    M = jmul(dh, Ms)
    if g("b1"):
        Es = jmul(jpow(R, 1 - ALF), jpoly(energy_coef(power_coef(r)), x))
        M = M + 2 * g("b1") * (1 + g("lt")) * jmul(Hh, Es)
    bg = g("x1") * T + g("x2") * T2
    bg[0] = bg[0] + g("x0")
    return M + jmul(Hh, bg)


OBS = {"m": (0, 0, 1.0), "chi": (0, 1, 1.0), "me": (1, 0, -1.0), "chi3": (0, 2, 2.0), "mme": (1, 1, -1.0),
       "mee": (2, 0, 2.0), "chi4": (0, 3, 6.0)}


def predict(jet, name):
    i, j, f = OBS[name]
    return f * jet[POS[(i, j)]]


# ---------------------------------------------------------------- universal function from the coefficients
def rho_of(r, th):
    return rho_derivs(r, 2 * np.asarray(th, float) ** 2 - 1)[0]


def r6_of(r):
    """r6 = 10 - C6 C2/C4^2 (T > T_c, h = 0) from the series M(H) at fixed t = 1: with x = theta^2,
    H = theta A(x), M = theta G(x); A/A0 = 1 + al1 x + al2 x^2, G/G0 = 1 + ga1 x + ga2 x^2"""
    c = rho_derivs(r, -1.0)
    rho = [c[0], 2 * c[1], 4 * c[2]]
    pw = lambda p: [1.0, p * b2, p * (p + 1) / 2 * b2 ** 2]          # (1 - b2 x)^(-p)
    D, E = pw(GAP), pw(BETA)
    al1, al2 = D[1] - 1, D[2] - D[1]
    ga1 = E[1] + rho[1] / rho[0]
    ga2 = E[2] + E[1] * rho[1] / rho[0] + rho[2] / rho[0]
    k3 = ga1 - al1
    k5 = 3 * al1 ** 2 - al2 - 3 * al1 * ga1 + ga2
    return 10 - 10 / 3 * k5 / k3 ** 2


def norms(r):
    """amplitudes: B (coexistence), Bc (critical isotherm), Cp (chi, T>Tc), Cm (chi, T<Tc), v3 and ratios"""
    B = m0 * rho_of(r, 1.0) / (b2 - 1) ** BETA
    th0 = 1 / np.sqrt(b2)
    Bc = m0 * th0 * rho_of(r, th0) / (ah * th0 * (1 - th0 ** 2)) ** (1 / DEL)
    Cp = m0 * rho_of(r, 0.0) / ah
    # low-T side by jets at t=-1, h=0+
    jm = model_jet(np.array([-1.0]), np.array([0.0]), r, {})
    jp = model_jet(np.array([1.0]), np.array([0.0]), r, {})
    j0 = model_jet(np.array([0.0]), np.array([1.0]), r, {})
    Cm, C3m = predict(jm, "chi")[0], predict(jm, "chi3")[0]
    C4p = predict(jp, "chi4")[0]
    out = dict(B=B, Bc=Bc, Cp=Cp, Cm=Cm)
    out["Rchi"] = Cp * B ** (DEL - 1) * Bc ** (-DEL)
    out["U2"] = Cp / Cm
    out["v3"] = -C3m * B / Cm ** 2
    out["R4p"] = -C4p * B * B / Cp ** 3
    out["R4m"] = predict(jm, "chi4")[0] * B * B / Cm ** 3
    out["v4"] = 3 * out["v3"] ** 2 - out["R4m"]
    out["r6"] = r6_of(r)
    M, Mt, Mtt = j0[POS[(0, 0)]][0], j0[POS[(1, 0)]][0], 2 * j0[POS[(2, 0)]][0]
    out["Qiso"] = M * Mtt / Mt ** 2
    z0 = (B / Bc) ** (1 / BETA)
    out["z0"] = z0
    out["fp0"] = Mt / M / z0                                # f'(0)/f(0)
    out["fpp0"] = Mtt / M / z0 ** 2
    return out


def fG(r, z, n=None):
    """f(z), f(0)=1, f -> (-z)^beta"""
    n = n or norms(r)
    z = np.asarray(z, float)
    t = z / n["z0"]
    R, th = invert(t, np.ones_like(t))
    return m0 * R ** BETA * th * rho_of(r, th) / n["Bc"]


def fG_deriv(r, z, n=None):
    """f'(z) and f_chi = (f - z f'/Delta)/delta"""
    n = n or norms(r)
    z = np.asarray(z, float)
    j = model_jet(z / n["z0"], np.ones_like(z), r, {})
    f = j[0] / n["Bc"]
    fp = j[POS[(1, 0)]] / n["Bc"] / n["z0"]
    return f, fp, j[POS[(0, 1)]] / n["Bc"]


if __name__ == "__main__":
    # self-checks: jets against finite differences; Maxwell relation for E_s; normalization of f
    rng = np.random.default_rng(1)
    r = np.array([1.0, 0.01, -0.004, 0.002])
    c = dict(a1=1.2, c1=-0.7, x0=-0.4, a2=2.0, c2=1.0, x1=3.0, b1=0.8, e1=0.5, g0=0.02, g1=-0.01)
    t = np.array([-0.003, -0.001, 0.0, 0.002, 0.004, 0.008])
    h = np.array([1e-4, 5e-4, 1e-3, 2e-3, 1e-3, 2e-4])
    j = model_jet(t, h, r, c)
    M = lambda t, h: model_jet(t, h, r, c)[0]
    et, eh = 1e-6, h * 1e-3
    print("chi ", np.max(np.abs((M(t, h + eh) - M(t, h - eh)) / (2 * eh) / predict(j, "chi") - 1)))
    print("me  ", np.max(np.abs((M(t + et, h) - M(t - et, h)) / (2 * et) / -predict(j, "me") - 1)))
    print("mee ", np.max(np.abs((M(t + 1e-5, h) - 2 * M(t, h) + M(t - 1e-5, h)) / 1e-10 / predict(j, "mee") - 1)))
    print("chi3", np.max(np.abs((M(t, h + eh) - 2 * M(t, h) + M(t, h - eh)) / eh ** 2 / predict(j, "chi3") - 1)))
    # Maxwell: dE_s/dh = dM_s/dt
    px = cheb_to_x(r)
    ec = energy_coef(px)
    def Es(t, h):
        R, th = invert(t, h)
        return R ** (1 - ALF) * np.polynomial.polynomial.polyval(th ** 2, ec)
    js = model_jet(t, h, r, {})
    print("Maxwell", np.max(np.abs((Es(t, h + eh) - Es(t, h - eh)) / (2 * eh) / js[POS[(1, 0)]] - 1)))
    n = norms(r)
    print(n)
    print("f(0)=", fG(r, 0.0), " f(-1e4)/(1e4)^beta=", fG(r, -1e4) / 1e4 ** BETA, " f(1e3) z^gamma=", fG(r, 1e3) * 1e3 ** GAM, n["Rchi"])
    # h=0 limits against small h
    print("low-T h->0:", model_jet(np.array([-0.002]), np.array([0.0]), r, c)[:3, 0], model_jet(np.array([-0.002]), np.array([1e-9]), r, c)[:3, 0])
    print("high-T h->0:", model_jet(np.array([0.002]), np.array([0.0]), r, c)[:3, 0], model_jet(np.array([0.002]), np.array([1e-9]), r, c)[:3, 0])
