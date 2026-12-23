"""Global least-squares fit of pooled data with eosfit.model_jet; bootstrap; closure test with synthetic data."""
import numpy as np
import eosfit as F


class Data:
    """rows: (tag, t, h, names, values, covariance)"""

    def __init__(self, rows):
        self.rows = rows
        self.t = np.array([r[1] for r in rows])
        self.h = np.array([r[2] for r in rows])
        self.W = []
        for r in rows:
            c = r[5]
            s = np.sqrt(np.diag(c))
            corr = c / np.outer(s, s)
            self.W.append(np.linalg.inv(np.linalg.cholesky(corr)) / s[None, :])
        self.ndata = sum(len(r[3]) for r in rows)

    def resid(self, jet, values=None):
        out = []
        pr = {k: F.predict(jet, k) for k in F.OBS}
        for i, r in enumerate(self.rows):
            v = r[4] if values is None else values[i]
            out.append(self.W[i] @ (v - np.array([pr[k][i] for k in r[3]])))
        return np.concatenate(out)


def unpack(p, nr, cn):
    return p[:nr], dict(zip(cn, p[nr:]))


START = dict(a1=0.0, c1=0.0, x0=0.0)
STEP = dict(a1=1e-3, c1=1e-3, x0=1e-4, a2=1e-1, c2=1e-1, x1=1e-2, b1=1e-3, e1=1e-2, a3=10., c3=10., x2=1., g0=1e-4, g1=1e-4, g2=1e-4, g3=1e-4, g4=1e-4, lt=1e-5, lh=1e-5, bc=1e-8)


def fit(data, nr, cn, p0=None, values=None, maxit=30, tol=1e-6, priors=None, verbose=False):
    """Gauss-Newton with numerical derivatives; priors = {name: (mean, sigma)} for correction parameters"""
    n = nr + len(cn)
    if p0 is None:
        p0 = np.zeros(n)
        p0[0] = 1.0
    p = p0.copy()
    steps = np.array([1e-5] * nr + [STEP[k] for k in cn])

    def res(p):
        r, c = unpack(p, nr, cn)
        z = data.resid(F.model_jet(data.t, data.h, r, c), values)
        if priors:
            z = np.concatenate([z, [(c[k] - m) / s for k, (m, s) in priors.items() if k in c]])
        return z
    r0 = res(p)
    c0 = r0 @ r0
    lam = 0.0
    for it in range(maxit):
        J = np.empty((len(r0), n))
        for k in range(n):
            q = p.copy()
            q[k] += steps[k]
            q2 = p.copy()
            q2[k] -= steps[k]
            J[:, k] = (res(q) - res(q2)) / (2 * steps[k])
        sc = np.sqrt((J * J).sum(0))
        A = J / sc
        while True:
            H = A.T @ A + lam * np.eye(n)
            dp = -np.linalg.solve(H, A.T @ r0) / sc
            try:
                with np.errstate(all="ignore"):
                    r1 = res(p + dp)
                c1 = r1 @ r1
            except Exception:
                c1 = np.inf
            if np.isfinite(c1) and c1 <= c0 * (1 + 1e-9) + 1e-9:
                break
            lam = max(lam * 10, 1e-6)
            if lam > 1e6:
                break
        if verbose:
            print(it, c0, c1, lam)
        done = abs(c0 - c1) < tol * max(1.0, 1e-3 * c0)
        p, r0, c0 = p + dp, r1, c1
        lam = lam / 10 if lam > 1e-9 else 0.0
        if done:
            break
    cov = np.linalg.inv(A.T @ A) / np.outer(sc, sc)
    return dict(p=p, chi2=c0, ndof=len(r0) - n, cov=cov, J=J, nr=nr, cn=cn, res=r0)


def derived(p, nr):
    return F.norms(p[:nr])


def derived_err(f, keys, extra=None):
    """linear error propagation of derived quantities"""
    p, nr = f["p"], f["nr"]
    n0 = derived(p, nr)
    G = np.zeros((len(keys), len(p)))
    for k in range(nr):
        q = p.copy(); q[k] += 1e-5
        q2 = p.copy(); q2[k] -= 1e-5
        a, b = derived(q, nr), derived(q2, nr)
        G[:, k] = [(a[x] - b[x]) / 2e-5 for x in keys]
    C = G @ f["cov"] @ G.T
    return {k: (n0[k], np.sqrt(C[i, i])) for i, k in enumerate(keys)}


def fG_table(f, z):
    p, nr = f["p"], f["nr"]
    v = F.fG(p[:nr], z)
    G = np.zeros((len(z), len(p)))
    for k in range(nr):
        q = p.copy(); q[k] += 1e-5
        q2 = p.copy(); q2[k] -= 1e-5
        G[:, k] = (F.fG(q[:nr], z) - F.fG(q2[:nr], z)) / 2e-5
    C = G @ f["cov"] @ G.T
    return v, C


KEYS = ["B", "Bc", "Cp", "Cm", "Rchi", "U2", "v3", "R4p", "Qiso", "z0", "fp0", "fpp0"]


def report(f, label=""):
    d = derived_err(f, KEYS)
    s = f"{label} chi2/dof={f['chi2']:.1f}/{f['ndof']}  " + " ".join(f"{k}={v:.6g}({e:.1g})" for k, (v, e) in d.items())
    e = np.sqrt(np.diag(f["cov"]))
    s += "\n    " + " ".join(f"{k}={f['p'][f['nr'] + i]:.4g}({e[f['nr'] + i]:.2g})" for i, k in enumerate(f["cn"]))
    s += "\n    rho: " + " ".join(f"{f['p'][i]:.5f}({e[i]:.1g})" for i in range(f["nr"]))
    return s


def names_for(tag, h, absflag):
    if h == 0 and absflag:
        return ["m", "chi", "me", "chi3", "mme", "mee"]
    if h == 0:
        return ["chi", "chi4"]
    return ["m", "chi", "me"]


def closure(points, relerr, seed=0):
    """synthetic data from a different functional form: rho with extra non-polynomial structure"""
    rng = np.random.default_rng(seed)
    # truth: polynomial of degree 9 with decreasing random coefficients
    r = np.array([1.0, 0.012, -0.006, 0.004, -0.0015, 0.0008, -0.0004, 0.0002, -0.0001, 0.00005])
    c = dict(a1=1.1, c1=-0.6, x0=-0.35, a2=2.0, c2=1.5, x1=2.0, b1=0.5, e1=0.3)
    rows = []
    for tag, t, h, ab in points:
        jet = F.model_jet(np.array([t]), np.array([h]), r, c)
        nm = names_for(tag, h, ab)
        v = np.array([F.predict(jet, k)[0] for k in nm])
        s = np.abs(v) * np.array([relerr * dict(m=1, chi=30, me=30, chi3=150, mme=150, mee=150, chi4=100)[k] for k in nm])
        if h == 0 and not ab:
            s[0] = v[0] * relerr
        rows.append((tag, t, h, nm, v + rng.normal(size=len(v)) * s, np.diag(s ** 2)))
    return Data(rows), r, c


if __name__ == "__main__":
    import points as P
    pts = [(p["id"], p["t"], p["h"], p["absflag"]) for p in P.all_points() if p["L"] == P.LEVELS[p["lev"]][1]]
    D, r, c = closure(pts, 1e-4)
    zz = np.array([-10, -5, -2, -1, -0.5, 0.5, 1, 1.5, 2, 3, 5, 10])
    print("truth", {k: round(float(v), 6) for k, v in F.norms(r).items()})
    for nr in (6, 8, 10):
        for cn in (["a1", "c1", "x0"], ["a1", "c1", "x0", "a2", "c2", "x1", "b1"]):
            f = fit(D, nr, cn)
            print(report(f, f"nr={nr} "))
            v, C = fG_table(f, zz)
            print("    f/true-1 (1e-4):", np.round((v / F.fG(r, zz) - 1) * 1e4, 2), " err", np.round(np.sqrt(np.diag(C)) / v * 1e4, 2))
