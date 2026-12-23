"""Final analysis: joint fit of the three lattice models, systematic variations, bootstrap, ratios read off directly (functions; the table is written by make_table.py).

    python calculations/simulation/analysis/scaling_fit.py [quick]        prints the fit and its variations (quick: 100 instead of 400 bootstrap replicas)
"""
import sys
import time
import numpy as np
import collect as C
import eosfit as F
import finite_size as FZ
import globalfit as G
import jointfit as JF
import models as MO
import points as P
import pool as PO

ZTAB = np.array([-30, -20, -15, -10, -8, -6, -5, -4, -3.5, -3, -2.5, -2, -1.75, -1.5, -1.25, -1, -0.75, -0.5, -0.25, 0, 0.25, 0.5, 0.75, 1, 1.25,
                 1.5, 1.75, 2, 2.25, 2.5, 2.75, 3, 3.5, 4, 5, 6, 8, 10, 15, 20, 30], float)
ANA = ["a1", "c1", "x0", "a2", "c2", "x1", "b1"]
RAT = ["Rchi", "U2", "v3", "R4p", "Qiso", "R4m", "v4", "r6"]


def split_tag(tag):
    if tag.startswith(("d115_", "isng_")):
        mo, rest = tag[:4], tag[5:]
    else:
        mo, rest = "d655", tag
    zn, r = rest.split("_x")
    lev, L = r.split("_L")
    return mo, zn, lev, int(L)


def names_for(mo, zn, h, ab, use):
    if h == 0 and ab:
        n = ["m", "chi", "me", "chi3", "mme", "mee"]
    elif h == 0:
        n = ["chi", "chi4"]
    else:
        n = ["m", "chi", "me"]
    if use == "m" and not (h == 0 and not ab):
        n = ["m"] if h > 0 else ["m", "chi"]
    if use == "third" and h > 0:
        n = n + ["chi3", "mme", "mee"]
    if use == "cum":                          # all cumulants up to fourth order on the low-temperature side
        if h == 0 and ab:
            n = n + ["chi4"]
        elif zn.startswith("z-") and float(zn[1:]) <= -2:
            n = n + ["chi3", "mme", "mee", "chi4"]
    return n


USE = "cum"        # data of the main fit: M, dM/dh, dM/dbeta; on the low-temperature side (z <= -2, h = 0+) all cumulants up to 4th order


FSE = dict(factors=None, main=True)     # finite-size effect of the low-temperature cumulants (finite_size.py); applied in the main fit?


def fse_factor(tag, nm, on=None):
    """value on the finite lattice divided by the value for infinite volume: T < Tc with z <= -2 or h = 0+; 1 for everything else, or if switched off"""
    on = FSE["main"] if on is None else on
    known = (FSE["factors"] or {}).get(tag, {}) if on else {}
    return np.array([known.get(k, 1.0) for k in nm])


def build(pts, models=("d655", "d115", "isng"), levels=("3", "4", "5", "7", "10", "14"), use=None, zsel=None, fse=None):
    use = use or USE
    sets, tags = {}, {}
    for mo in models:
        rows, tg = [], []
        for tag, p in pts.items():
            m, zn, lev, L = split_tag(tag)
            if m != mo or lev not in levels or (lev in P.LEVELS and L != P.LEVELS[lev][1]):
                continue
            if zsel and not zsel(zn):
                continue
            nm = names_for(mo, zn, p.h, p.absflag, use)
            v, c, n = p.table(nm)
            if n < len(nm) + 8:
                continue
            f = fse_factor(tag, nm, fse)
            v, c = v / f, c / np.outer(f, f)
            rows.append((tag, MO.MODELS[mo]["bc"] - p.beta, p.h, nm, v, c * (n - 1) / (n - len(nm) - 2)))
            tg.append(tag)
        if rows:
            sets[mo] = G.Data(rows)
            tags[mo] = tg
    return sets, tags


def priors(models, scale=1.0, sprior=None):
    pri = {}
    for n in models:
        w = 30.0 if n == "isng" else 10.0
        for k, e in (("a2", w), ("c2", w), ("x1", 10.0), ("b1", 2.0), ("eg", 5.0 if n == "isng" else 3.0), ("a3", 200.0 if n == "isng" else 50.0),
                     ("c3", 200.0 if n == "isng" else 50.0), ("e1", 10.0), ("x2", 100.0)):
            pri[(n, k)] = (0.0, e * scale)
    if sprior:
        pri[("d655", "s")] = sprior
    return pri


BCERR = {"d655": 2.5e-8, "d115": 2e-7, "isng": 5e-9}       # errors of the literature values of beta_c


def joint(sets, nr=10, ng=4, ng2=2, ana=None, scale=1.0, sprior=None, p0=None, gref=None, verbose=False, gfree=None, start=None, n3=0, bcfree=False):
    ms = list(sets)
    if gfree:                                  # one model with a free omega term, gfree = (number of coefficients, prior width)
        pr = priors(ms, scale)
        pr.update({("g", k): (0.0, gfree[1]) for k in range(gfree[0])})
        J = JF.Joint(sets, nr, gfree[0], 0, ana=ana or ANA, priors=pr, gref=ms[0])
    elif len(ms) == 1 and gref is None:
        J = JF.Joint(sets, nr, 0, 0, ana=ana or ANA, priors=priors(ms, scale))
    else:
        J = JF.Joint(sets, nr, ng, ng2 + n3, ana=ana or ANA, ref="d655" if "d655" in sets else ms[0], gref=gref or ("isng" if "isng" in ms else "d115"), priors={**priors(ms, scale, sprior), **({(n, "bc"): (0.0, BCERR[n]) for n in ms} if bcfree else {})},
                     eg=[n for n in ms if n != "d655"], n3=n3, fixbc=not bcfree)
    staged = True
    if start is not None and F.BASIS == "cheb":       # start from a previous solution {(group, name): value}
        if J.gref and (J.gref, "s") in start:         # the previous solution was normalized to another model: convert g, g2, s
            a = start[(J.gref, "s")]
            start = {k: (v * a if k[0] == "g" else v * a * a if k[0] == "g2" else v / a if k[1] == "s" else v) for k, v in start.items()}
        p0 = np.array([start.get(k, 0.0) for k in J.par])
        staged = False
    if p0 is None:
        p0 = np.zeros(len(J.par))
        p0[0] = 1.0
        if F.BASIS == "spline":
            p0[:nr] = 1.0
        for (n, k), i in J.ix.items():
            if k == "s":
                p0[i] = {"d655": 0.01, "d115": -0.4, "isng": 1.0}[n]
            if n != J.ref and k in ("lt", "lh") and n in MO.MODELS:
                m, r = MO.MODELS[n], MO.MODELS[J.ref]
                # M = lh*Ms(lt t, lh h):  Bc'/Bc = lh^(1+1/delta), B'/B = lh lt^beta
                lh = (m["Bc"] / r["Bc"]) ** (1 / (1 + 1 / F.DEL))
                lt = (m["B"] / r["B"] / lh) ** (1 / F.BETA)
                p0[i] = (lt if k == "lt" else lh) - 1
            if n == "g" and k == 0:
                p0[i] = 0.2
    f = J.fit(p0, verbose=verbose, staged=staged)
    return J, f


def restart(sets, J, f, n=4, seed=3):
    """is the solution the global minimum?  n further fits from strongly perturbed starting points; the best one is returned"""
    rng = np.random.default_rng(seed)
    e = np.sqrt(np.diag(f["cov"]))
    best = (J, f)
    out = [f["chi2"]]
    if len(J.names) == 1:
        return best
    for k in range(n):
        p0 = {}
        for key, i in J.ix.items():
            big = key[0] in ("g", "g2") or key[1] == "s"
            p0[key] = f["p"][i] * (1 + 0.5 * rng.standard_normal()) if big else f["p"][i] + 3 * e[i] * rng.standard_normal()
        try:
            J2, f2 = joint(sets, start=p0)
        except Exception as x:
            print("   restart failed", repr(x)[:80])
            continue
        out.append(f2["chi2"])
        if f2["chi2"] < best[1]["chi2"] - 1e-3:
            best = (J2, f2)
    print("chi2 of the main fit from the staged start and from", n, "perturbed starting points:", " ".join(f"{x:.3f}" for x in out))
    return best


def values(f, z=ZTAB):
    r = f["p"][:f["nr"]]
    n = F.norms(r)
    fv, fp, fc = F.fG_deriv(r, z, n)
    return fv, fp, fc, n


def peaks(r):
    """position and height of the maxima of f_chi(z) and of -f'(z)"""
    n = F.norms(r)
    out = []
    for lo, hi, sel in ((0.8, 3.0, 2), (0.0, 2.0, 1)):
        z = np.linspace(lo, hi, 111)
        y = F.fG_deriv(r, z, n)[sel] * (1 if sel == 2 else -1)
        k = int(np.clip(np.argmax(y), 3, len(z) - 4))
        c = np.polyfit(z[k - 3:k + 4] - z[k], y[k - 3:k + 4], 4)
        dc = np.polyder(c)
        x = 0.0
        for _ in range(20):
            x -= np.polyval(dc, x) / np.polyval(np.polyder(dc), x)
        out += [z[k] + x, np.polyval(c, x)]
    return np.array(out)


def taylor_z0(r, nb=5, zm=0.7):
    """b_1..b_nb of f = 1 + b_1 z + b_2 z^2 + ... from the global representation (Chebyshev interpolation on |z| < zm; the
    nearest singularity is at |z| ~ 2.4, so degree 20 is exact to rounding)"""
    x = np.cos(np.pi * (np.arange(21) + 0.5) / 21)
    c = np.polynomial.chebyshev.cheb2poly(np.polynomial.chebyshev.chebfit(x, F.fG(r, zm * x), 20))
    return c[1:nb + 1] / zm ** np.arange(1, nb + 1) / c[0]


def chi_peak(r):
    """position z_p of the maximum of chi at fixed field, and its height divided by the value at t = 0"""
    p = peaks(r)
    return np.array([p[0], p[1] * F.DEL])


def derr(f, fun):
    """value and error of an arbitrary function of the coefficients r, by linear propagation"""
    r, nr = f["p"][:f["nr"]], f["nr"]
    g = []
    for k in range(nr):
        a, b = r.copy(), r.copy()
        a[k] += 1e-5
        b[k] -= 1e-5
        g.append((fun(a) - fun(b)) / 2e-5)
    g = np.array(g).T
    return fun(r), np.sqrt(np.diag(g @ f["cov"][:nr, :nr] @ g.T))


def free_energy(r):
    """amplitude ratios of the singular free energy F = F_pm |t|^(2-alpha), fixed by M alone because F must be analytic on the
    critical isotherm (Maxwell relation, no integration constant): U0 = A+/A- = F+/F-, Rc = alpha A+ C+/B^2"""
    e = F.energy_coef(F.power_coef(r))
    n = F.norms(r)
    Fp, Fm = e[0] / (2 - F.ALF), -np.sum(e) * (F.b2 - 1) ** (F.ALF - 1) / (2 - F.ALF)
    return np.array([Fp / Fm, F.ALF * (1 - F.ALF) * (2 - F.ALF) * Fp * n["Cp"] / n["B"] ** 2])


def variants(pts, main, quick=False, only=None):
    """dictionary label -> (f on ZTAB, ratios, chi2, ndof)"""
    out = {}
    allm = [m for m in ("d655", "d115", "isng") if any(split_tag(t)[0] == m for t in pts)]

    def run(lab, bkw=None, jkw=None, inflate=None):
        if only and lab not in only:
            return
        t0 = time.time()
        try:
            s, _ = build(pts, **{**dict(models=allm), **(bkw or {})})
            kw = dict(jkw or {})
            if not lab.startswith(("quintic", "map")):
                kw["start"] = main["start"]
            if inflate:
                # the D=0.655 data keep only a fraction 1/inflate of their information: enough to pin the two metric factors, nothing else;
                # started from the joint solution (a cold start of the two-model fit can end in a local minimum)
                s["d655"] = G.Data([(rw[0], rw[1], rw[2], rw[3], rw[4], rw[5] * inflate) for rw in s["d655"].rows])
            J, f = joint(s, **kw)
            if inflate:                                    # chi2 and degrees of freedom of the other two models (6 = net parameters that belong to D=0.655)
                f["chi2"], f["ndof"] = f["chi2"] - f["chi"]["d655"][0], f["ndof"] - f["chi"]["d655"][1] + 6
            fv, fp, fc, n = values(f)
            cv = G.fG_table(f, ZTAB)[1]
            ev = np.sqrt(np.diag(cv))
            er = {k: float(e) for k, (v, e) in G.derived_err(f, RAT).items()}
            out[lab] = dict(f=fv, err=ev, cov=cv, ratios={k: float(n[k]) for k in RAT}, rerr=er, chi2=float(f["chi2"]), ndof=int(f["ndof"]), fp=fp, fc=fc,
                            fe=free_energy(f["p"][:f["nr"]]), tay=derr(f, taylor_z0), pk=derr(f, chi_peak))
            dz = (fv / main["f"] - 1) * 1e4
            sel = [int(np.argmin(abs(ZTAB - z))) for z in (-5, -2, -1, -0.5, 0.5, 1, 1.5, 2, 3, 5, 10)]
            print(f"  {lab:26s} chi2/dof={f['chi2']:.0f}/{f['ndof']} Rchi={n['Rchi']:.5f} U2={n['U2']:.4f} v3={n['v3']:.4f} R4p={n['R4p']:.3f} Q={n['Qiso']:.4f} R4m={n['R4m']:.2f} r6={n['r6']:.3f} | dev 1e-4: "
                  + " ".join(f"{dz[i]:.2f}" for i in sel) + f"  ({time.time() - t0:.0f}s)")
        except Exception as e:
            print("  ", lab, "FAILED", repr(e)[:200])
    run("nr=8", None, dict(nr=8))
    run("nr=9", None, dict(nr=9))
    run("nr=11", None, dict(nr=11))
    run("nr=12", None, dict(nr=12))
    run("xi>=4", dict(levels=("4", "5", "7", "10", "14")))
    run("xi>=5", dict(levels=("5", "7", "10", "14")))
    if len(allm) > 1:
        run("D=0.655 alone, no omega", dict(models=["d655"]))
        run("D=0.655 + D=1.15", dict(models=["d655", "d115"])) if "d115" in allm else None
        run("D=0.655 + Ising", dict(models=["d655", "isng"])) if "isng" in allm else None
        run("ng=3,ng2=2", None, dict(ng=3))
        run("ng=5,ng2=3", None, dict(ng=5, ng2=3))
        run("third order in omega", None, dict(n3=2))
        run("beta_c free within errors", None, dict(bcfree=True))
        if "d115" in allm and "isng" in allm:
            run("D=1.15 + Ising only", dict(models=allm), None, inflate=1e4)
    else:
        run("omega term, 1 coef, 0.01", None, dict(gfree=(1, 0.01)))
        run("omega term, 3 coef, 0.01", None, dict(gfree=(3, 0.01)))
    run("third-order analytic", None, dict(ana=ANA + ["a3", "c3", "e1", "x2"]))
    run("priors x 3", None, dict(scale=3.0))
    run("priors / 2", None, dict(scale=0.5))
    run("with third cumulants", dict(use="third"))
    run("without higher cumulants", dict(use="std"))
    if FSE["factors"]:
        run("without finite-size correction" if FSE["main"] else "with finite-size correction", dict(fse=not FSE["main"]))
    run("m only (no derivatives)", dict(use="m"))
    # representation
    b0 = F.b2
    F.set_map(basis="spline")
    run("quintic spline, 11 coef", None, dict(nr=11))
    run("quintic spline, 13 coef", None, dict(nr=13))
    F.set_map(basis="cheb")
    F.set_map(b2_new=1.28)
    run("map b2=1.28", None, dict(nr=11))
    F.set_map(b2_new=1.45)
    run("map b2=1.45", None, dict(nr=11))
    F.set_map(b2_new=b0)
    # inputs
    for mo, e in (("d655", 2.5e-8),):
        old = MO.MODELS[mo]["bc"]
        MO.MODELS[mo]["bc"] = old + e
        run("beta_c(0.655) + 1 sigma")
        MO.MODELS[mo]["bc"] = old
    return out


def bootstrap(pts, J, f, tags, nb=400, seed=5):
    rng = np.random.default_rng(seed)
    names = {n: [rw[3] for rw in J.sets[n].rows] for n in J.names}
    B = {n: [pts[t].boot(nm, rng, nb) / fse_factor(t, nm) for t, nm in zip(tags[n], names[n])] for n in J.names}
    sc = np.sqrt((f["J"] ** 2).sum(0))
    A = f["J"] / sc
    pin = np.linalg.solve(A.T @ A, A.T) / sc[:, None]
    ps = []
    for b in range(nb):
        z = J.res(f["p"], {n: [x[b] for x in B[n]] for n in J.names})
        ps.append(f["p"] - pin @ z)
    ps = np.array(ps)
    fb, rb = [], []
    for p in ps:
        n = F.norms(p[:f["nr"]])
        fb.append(F.fG_deriv(p[:f["nr"]], ZTAB, n))
        rb.append([n[k] for k in RAT + ["B", "Bc", "Cp", "Cm", "z0"]])
    return np.array(fb), np.array(rb), ps[:, :f["nr"]]


def direct(pts):
    """ratios read directly from single simulation points, no fit"""
    print("direct ratios (no fit) against the scale of the corrections")
    for mo in ("d655", "d115", "isng"):
        pre = "" if mo == "d655" else mo + "_"
        for lev in ("3", "4", "5", "7", "10", "14"):
            L = P.LEVELS.get(lev, (14, 176))[1]
            s = f"  {mo} xi-level {lev:>2s}:"
            p = pts.get(f"{pre}zminf_x{lev}_L{L}")
            if p is not None:
                v, jk, n = p.jack(p.obs)
                q = lambda o: -o["chi3"] * o["m"] / o["chi"] ** 2
                e = np.sqrt((n - 1) * np.var(q(jk)))
                s += f" v3={q(v):.4f}({e:.4f}) at t={MO.MODELS[mo]['bc'] - p.beta:.5f}"
            p = pts.get(f"{pre}z+00.00_x{lev}_L{L}")
            if p is not None:
                v, jk, n = p.jack(p.obs)
                q = lambda o: o["m"] * o["mee"] / o["me"] ** 2
                e = np.sqrt((n - 1) * np.var(q(jk)))
                s += f"   M*Mtt/Mt^2={q(v):.4f}({e:.4f}) at h={p.h:.3g}"
            if len(s) > 28:
                print(s)


def main():
    files, quick = C.FILES, "quick" in sys.argv
    data = PO.merge([C.load(f) for f in files])
    pts = PO.pool(data)
    hours = {}
    for t, p in pts.items():
        hours[split_tag(t)[0]] = hours.get(split_tag(t)[0], 0) + p.wall / 3600
    print("thread-hours", {k: round(v, 1) for k, v in hours.items()}, "runs", sum(p.nruns for p in pts.values()))
    ln_mu, e, c2, nd = FZ.calibrate(data)[:4]
    print(f"finite-size effect: mass function ln mu = {ln_mu:.4f}({e:.4f}), chi2/dof = {c2:.1f}/{nd}")
    FSE["factors"] = FZ.factors(pts, ln_mu)
    ms = [m for m in ("d655", "d115", "isng") if m in hours]
    sets, tags = build(pts, models=ms)
    J, f = joint(sets)
    J, f = restart(sets, J, f)
    print(J.report(f, "MAIN"))
    direct(pts)
    fv, fp, fc, n = values(f)
    main_ = dict(f=fv, ratios=n, start={k: f["p"][i] for k, i in J.ix.items()})
    fb, rb, ps = bootstrap(pts, J, f, tags, 100 if quick else 400)
    es = fb[:, 0].std(0, ddof=1)
    print("bootstrap rel. err (1e-4):", " ".join(f"{z:g}:{a / b * 1e4:.2f}" for z, a, b in zip(ZTAB, es, fv)))
    rerr = dict(zip(RAT + ["B", "Bc", "Cp", "Cm", "z0"], rb.std(0, ddof=1)))
    print("bootstrap errors of ratios:", {k: float(f"{v:.2g}") for k, v in rerr.items()})
    var = variants(pts, main_, quick)
    return dict(pts=pts, J=J, f=f, fv=fv, fp=fp, fc=fc, n=n, fb=fb, rb=rb, ps=ps, rerr=rerr, var=var, files=files, hours=hours)


if __name__ == "__main__":
    t0 = time.time()
    R = main()
    print("total time", round(time.time() - t0), "s")
