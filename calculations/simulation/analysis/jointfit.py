"""Joint fit of several models (values of D) in the same universality class.

Shared: the scaling function rho(theta), the shape G(theta) of the leading correction to scaling (omega = 0.82968) and
the shape G2 of its second order.  Per model: beta_c shift (optional), two metric factors (reference model: none),
analytic corrections, amplitude s of the leading correction.
   M = lam_h dh * m0 R^beta theta rho(theta) [1 + s (1 + eg t) G(theta) R^(omega nu) + s^2 G2(theta) R^(2 omega nu)] + ...
Normalization of G: s = 1 for the model named in `gref`.
"""
import numpy as np
import eosfit as F
import globalfit as G
from eosfit import jconst, jmul, jpow, jpoly, jinvert, POS

ANA = ["a1", "c1", "x0", "a2", "c2", "x1", "b1", "a3", "c3", "e1", "x2"]


def model(t, h, r, c, s, g, g2, lin=False, n3=0):
    """as eosfit.model_jet, with the correction factor [1 + s G R^w + s^2 G2 R^2w + s^3 G3 R^3w]; the last n3 entries of g2 are
    the coefficients of G3; lin=True also returns the exact derivatives with respect to the linear parameters r_n, g_n, g2_n,
    x0, x1, x2"""
    m2 = len(g2) - n3
    q = lambda k: c.get(k, 0.0)
    T, H = jconst(np.asarray(t, float) + q("bc")), jconst(np.asarray(h, float))
    T[POS[(1, 0)]] = 1
    H[POS[(0, 1)]] = 1
    T2 = jmul(T, T)
    T3 = jmul(T2, T)
    H2 = jmul(H, H)
    lt, lh = 1 + q("lt"), 1 + q("lh")
    ut = lt * (T + q("a1") * T2 + q("a2") * T3 + q("a3") * jmul(T2, T2) + q("b1") * H2)
    fac = q("c1") * T + q("c2") * T2 + q("c3") * T3
    fac[0] = fac[0] + 1
    uh = lh * jmul(H, fac + q("e1") * H2)
    dh = lh * (fac + 3 * q("e1") * H2)
    R, th = jinvert(ut, uh)
    x = jmul(th, th)
    rho0 = rho = F.jrho(r, x)
    kfac = None
    if s != 0 and len(g):
        w = jpow(R, F.OMEGA * F.NU)
        k = s * jmul(jpoly(F.cheb_to_x(g), x), w)
        if q("eg"):                                       # t-dependence of the irrelevant scaling field
            k = k + q("eg") * jmul(T, k)
        k = k + jconst(np.ones(np.shape(T[0])))
        if m2:
            k = k + s * s * jmul(jpoly(F.cheb_to_x(g2[:m2]), x), jmul(w, w))
        if n3:
            k = k + s ** 3 * jmul(jpoly(F.cheb_to_x(g2[m2:]), x), jmul(w, jmul(w, w)))
        rho = jmul(rho, k)
        kfac = k
    W = jmul(dh, F.m0 * jmul(jpow(R, F.BETA), th))
    M = jmul(W, rho)
    if q("b1"):
        M = M + 2 * q("b1") * lt * jmul(H, jmul(jpow(R, 1 - F.ALF), jpoly(F.energy_coef(F.power_coef(r)), x)))
    bg = q("x1") * T + q("x2") * T2
    bg[0] = bg[0] + q("x0")
    M = M + jmul(H, bg)
    if not lin:
        return M
    d = {}
    Wk = W if kfac is None else jmul(W, kfac)
    n = len(r)
    Es0 = None
    for i in range(n):
        u = np.zeros(n)
        u[i] = 1.0
        d[("r", i)] = jmul(Wk, F.jrho(u, x))
        if q("b1"):
            if Es0 is None:
                Es0 = 2 * q("b1") * lt * jmul(H, jpow(R, 1 - F.ALF))
            d[("r", i)] = d[("r", i)] + jmul(Es0, jpoly(F.energy_coef(F.power_coef(u)), x))
    if len(g):
        w = jpow(R, F.OMEGA * F.NU)
        A = s * jmul(jmul(W, rho0), w)
        A = A + q("eg") * jmul(T, A)
        for i in range(len(g)):
            u = np.zeros(len(g))
            u[i] = 1.0
            d[("g", i)] = jmul(A, jpoly(F.cheb_to_x(u), x))
        A = s * s * jmul(jmul(W, rho0), jmul(w, w))
        for i in range(m2):
            u = np.zeros(m2)
            u[i] = 1.0
            d[("g2", i)] = jmul(A, jpoly(F.cheb_to_x(u), x))
        A = s * jmul(A, w)
        for i in range(n3):
            u = np.zeros(n3)
            u[i] = 1.0
            d[("g2", m2 + i)] = jmul(A, jpoly(F.cheb_to_x(u), x))
    d["x0"], d["x1"], d["x2"] = H, jmul(H, T), jmul(H, T2)
    return M, d


class Joint:
    def __init__(self, sets, nr=10, ng=4, ng2=0, ana=None, ref=None, gref=None, priors=None, fixbc=True, eg=None, n3=0):
        """sets: dict name -> globalfit.Data; ana: list of analytic corrections (common list) ; ref: reference model;
        ng2 counts the coefficients of G2 and of G3 together, the last n3 belong to G3"""
        self.sets, self.nr, self.ng, self.ng2, self.n3 = sets, nr, ng, ng2, n3
        self.names = list(sets)
        self.ref = ref or self.names[0]
        self.gref = gref
        self.ana = ana or ANA[:7]
        self.priors = priors or {}
        self.par = [("r", k) for k in range(nr)] + [("g", k) for k in range(ng)] + [("g2", k) for k in range(ng2)]
        for n in self.names:
            self.par += [(n, k) for k in self.ana]
            if n != self.ref:
                self.par += [(n, "lt"), (n, "lh")]
            if ng and n != self.gref:
                self.par.append((n, "s"))
            if ng and n in (eg or []):
                self.par.append((n, "eg"))
            if not fixbc:
                self.par.append((n, "bc"))
        self.ix = {p: i for i, p in enumerate(self.par)}
        self.steps = np.array([self.step(p) for p in self.par])

    @staticmethod
    def step(p):
        if p[0] in ("r",):
            return 1e-5
        if p[0] in ("g", "g2"):
            return 1e-4
        return {"lt": 1e-5, "lh": 1e-5, "s": 1e-3, "bc": 1e-9, "eg": 1e-1}.get(p[1]) or G.STEP[p[1]]

    def split(self, p):
        r = p[:self.nr]
        g = p[self.nr:self.nr + self.ng]
        g2 = p[self.nr + self.ng:self.nr + self.ng + self.ng2]
        out = {}
        for n in self.names:
            c = {k: p[i] for (m, k), i in self.ix.items() if m == n}
            s = c.pop("s", 1.0 if n == self.gref else 0.0)
            out[n] = (c, s)
        return r, g, g2, out

    def res(self, p, values=None, only=None):
        r, g, g2, out = self.split(p)
        z = []
        for n in self.names:
            D = self.sets[n]
            c, s = out[n]
            z.append(D.resid(model(D.t, D.h, r, c, s, g, g2, n3=self.n3), None if values is None else values[n]))
        for (n, k), (m, e) in self.priors.items():
            if (n, k) in self.ix:
                z.append([(p[self.ix[(n, k)]] - m) / e])
        return np.concatenate(z)

    def jac(self, p, n0):
        """exact derivatives for the linear parameters, central differences for the others, block structure used"""
        r, g, g2, out = self.split(p)
        J = np.zeros((n0, len(p)))
        k0 = 0
        for n in self.names:
            D = self.sets[n]
            c, s = out[n]
            nd = D.ndata

            def white(jet):
                pr = {k: F.predict(jet, k) for k in F.OBS}
                return np.concatenate([D.W[i] @ np.array([pr[k][i] for k in rw[3]]) for i, rw in enumerate(D.rows)])
            _, d = model(D.t, D.h, r, c, s, g, g2, lin=True, n3=self.n3)
            for key, jet in d.items():
                ik = key if isinstance(key, tuple) else (n, key)
                if ik in self.ix:
                    J[k0:k0 + nd, self.ix[ik]] = -white(jet)
            for (m, k), i in self.ix.items():
                if m != n or k in ("x0", "x1", "x2"):
                    continue
                st = self.steps[i]
                if k == "s":
                    a = model(D.t, D.h, r, c, s + st, g, g2, n3=self.n3)
                    b = model(D.t, D.h, r, c, s - st, g, g2, n3=self.n3)
                else:
                    a = model(D.t, D.h, r, {**c, k: c.get(k, 0.0) + st}, s, g, g2, n3=self.n3)
                    b = model(D.t, D.h, r, {**c, k: c.get(k, 0.0) - st}, s, g, g2, n3=self.n3)
                J[k0:k0 + nd, i] = -white((a - b) / (2 * st))
            k0 += nd
        for (n, k), (m, e) in self.priors.items():
            if (n, k) in self.ix:
                J[k0, self.ix[(n, k)]] = 1.0 / e
                k0 += 1
        return J

    def jac_num(self, p, n0):
        J = np.empty((n0, len(p)))
        for k in range(len(p)):
            a, b = p.copy(), p.copy()
            a[k] += self.steps[k]
            b[k] -= self.steps[k]
            J[:, k] = (self.res(a) - self.res(b)) / (2 * self.steps[k])
        return J
    def _solve(self, p0, free, verbose=0, nfev=200):
        """trust-region least squares over the parameters in the boolean mask free"""
        from scipy.optimize import least_squares
        idx = np.where(free)[0]
        n0 = len(self.res(p0))

        def fun(q):
            p = p0.copy()
            p[idx] = q
            with np.errstate(all="ignore"):
                z = self.res(p)
            return np.where(np.isfinite(z), z, 1e6)

        def jac(q):
            p = p0.copy()
            p[idx] = q
            return self.jac(p, n0)[:, idx]
        s = least_squares(fun, p0[idx], jac=jac, method="lm", x_scale="jac", ftol=1e-12, xtol=1e-12, gtol=1e-12, max_nfev=nfev)
        p = p0.copy()
        p[idx] = s.x
        if verbose:
            print("   stage: free", len(idx), "nfev", s.nfev, "chi2", 2 * s.cost, s.message)
        return p, 2 * s.cost

    def fit(self, p0=None, verbose=False, staged=True, **kw):
        p = np.zeros(len(self.par)) if p0 is None else p0.copy()
        if p0 is None:
            p[0] = 1.0
            for n in self.names:
                if (n, "s") in self.ix:
                    p[self.ix[(n, "s")]] = 0.01
        grp = np.array([a for a, _ in self.par], dtype=object)
        key = np.array([str(b) for _, b in self.par], dtype=object)
        allf = np.ones(len(p), bool)
        if staged and len(self.names) > 1:
            # 1: reference model alone, no omega term
            isg = np.isin(grp, ["g", "g2"])
            q = p.copy()
            q[isg] = 0.0
            others = {n: self.sets[n] for n in self.names if n != self.ref}
            sub = Joint({self.ref: self.sets[self.ref]}, self.nr, 0, 0, ana=self.ana, priors={k: v for k, v in self.priors.items() if k[0] == self.ref and k[1] not in ("s", "eg")})
            q1 = np.zeros(len(sub.par))
            for k, i in sub.ix.items():
                q1[i] = q[self.ix[k]]
            q1, c1 = sub._solve(q1, np.ones(len(q1), bool), verbose)
            for k, i in sub.ix.items():
                p[self.ix[k]] = q1[i]
            if (self.ref, "s") in self.ix:
                p[self.ix[(self.ref, "s")]] = 0.0
            # 2: other models with rho fixed: metric factors first, then their corrections, then the omega term
            oth = np.isin(grp, list(others))
            p, _ = self._solve(p, oth & np.isin(key, ["lt", "lh"]), verbose)
            p, _ = self._solve(p, (oth & ~np.isin(key, ["s", "eg", "a2", "c2", "x1", "b1", "a3", "c3", "e1", "x2"])) | (grp == "g"), verbose)
            p, _ = self._solve(p, (oth & (key != "eg")) | isg, verbose)
        p, c0 = self._solve(p, allf, verbose, 400)
        r0 = self.res(p)
        J = self.jac(p, len(r0))
        sc = np.sqrt((J * J).sum(0)) + 1e-300
        A = J / sc
        cov = np.linalg.inv(A.T @ A) / np.outer(sc, sc)
        chi = {}
        i = 0
        for n in self.names:
            k = self.sets[n].ndata
            chi[n] = (float((r0[i:i + k] ** 2).sum()), k)
            i += k
        return dict(p=p, chi2=float(r0 @ r0), ndof=len(r0) - len(p), cov=cov, J=J, nr=self.nr, cn=[], res=r0, chi=chi)
    def lin(self, f, values):
        z = self.res(f["p"], values)
        return f["p"] - np.linalg.lstsq(f["J"], z, rcond=None)[0]

    def report(self, f, label=""):
        d = G.derived_err(f, G.KEYS)
        s = f"{label} chi2/dof={f['chi2']:.1f}/{f['ndof']} " + " ".join(f"{n}:{a:.0f}/{b}" for n, (a, b) in f["chi"].items())
        s += "\n    " + " ".join(f"{k}={v:.6g}({e:.1g})" for k, (v, e) in d.items())
        e = np.sqrt(np.diag(f["cov"]))
        for n in self.names:
            s += f"\n    {n}: " + " ".join(f"{k}={f['p'][i]:.4g}({e[i]:.2g})" for (m, k), i in self.ix.items() if m == n)
        for nm in ("g", "g2"):
            q = [i for (m, k), i in self.ix.items() if m == nm]
            if q:
                s += f"\n    {nm}: " + " ".join(f"{f['p'][i]:.4f}({e[i]:.2g})" for i in q)
        return s


if __name__ == "__main__":
    # closure test: three synthetic models with a common function and common correction shape
    import points as P
    rng = np.random.default_rng(3)
    r = np.array([1.0, -0.003, -0.002, 0.0003, -0.0001, 0.0001, 0.00005, 0, 0, 0])
    g, g2 = np.array([0.35, -0.12, 0.03, 0.01]), np.array([0.2, 0.1])
    truth = {"d655": (dict(a1=1.4, c1=1.0, x0=-0.06, a2=2, c2=1, x1=0.5, b1=0.3), 0.03),
             "d115": (dict(a1=1.0, c1=0.6, x0=-0.03, a2=1, c2=1, x1=0.2, b1=0.2, lt=-0.05, lh=0.02), 1.0),
             "ising": (dict(a1=2.0, c1=1.6, x0=-0.12, a2=5, c2=3, x1=0.5, b1=0.3, lt=0.4, lh=0.35), -1.6)}
    zs = {"d655": P.ZGRID, "d115": [-np.inf, -7.5, -4, -2, -0.8, 0, 0.8, 1.7, 2.8, 5.5, np.inf]}
    zs["ising"] = zs["d115"]
    sets = {}
    for n, (c, s) in truth.items():
        rows = []
        for z in zs[n]:
            for lev, (xi, L) in P.LEVELS.items():
                t, h, _ = P.point(z, xi)
                t, h = t / (1 + c.get("lt", 0)), h / (1 + c.get("lh", 0))
                ab = int(z == -np.inf)
                nm = G.names_for("", h, ab)
                j = model(np.array([t]), np.array([h]), r, c, s, g, g2)
                v = np.array([F.predict(j, k)[0] for k in nm])
                base = {"3": 2e-5, "4": 3e-5, "5": 5e-5, "7": 1e-4, "10": 2e-4}[lev] * (3 if z > 0.9 else 1) * (1 if n == "d655" else 1.5)
                e = np.abs(v) * base * np.array([dict(m=1, chi=30, me=30, chi3=150, mme=150, mee=150, chi4=100)[k] for k in nm])
                if h == 0 and not ab:
                    e[0] = v[0] * base
                rows.append((f"{z}{lev}", t, h, nm, v + rng.normal(size=len(v)) * e, np.diag(e ** 2)))
        sets[n] = G.Data(rows)
    zz = np.array([-10, -5, -2, -1, -0.5, 0.5, 1, 1.5, 2, 3, 5, 10])
    pri = {(n, k): (0, w) for n in sets for k, w in (("a2", 10), ("c2", 10), ("x1", 5), ("b1", 2))}
    f0 = G.fit(sets["d655"], 10, F.CORR[:7], priors={k: (0, w) for k, w in (("a2", 10), ("c2", 10), ("x1", 5), ("b1", 2))})
    print(G.report(f0, "single model, correction ignored"))
    v, C = G.fG_table(f0, zz)
    print("   dev(1e-4)", np.round((v / F.fG(r, zz) - 1) * 1e4, 2), "err", np.round(np.sqrt(np.diag(C)) / v * 1e4, 2))
    print("truth", {k: round(float(v), 6) for k, v in F.norms(r).items()})
    for use, ng, ng2 in ((("d655", "d115"), 4, 2), (("d655", "d115", "ising"), 4, 2)):
        J = Joint({n: sets[n] for n in use}, 10, ng, ng2, gref="d115", priors=pri)
        f = J.fit()
        print(J.report(f, str(use)))
        v, C = G.fG_table(f, zz)
        print("   dev(1e-4)", np.round((v / F.fG(r, zz) - 1) * 1e4, 2), "err", np.round(np.sqrt(np.diag(C)) / v * 1e4, 2))
