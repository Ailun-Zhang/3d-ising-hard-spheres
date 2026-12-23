"""Complete analysis of the simulation: scaling function f(z) at 41 values of z and universal ratios, with statistical and systematic errors.

    python calculations/simulation/analysis/make_table.py                   writes build/simulation/table.json (about 9 minutes on one core)
    python calculations/simulation/analysis/make_table.py --compare FILE    a table against data/simulation/table.json

Error rule.  Statistical: 400 bootstrap replicas of the whole fit.  Systematic, added in quadrature: rms deviation of the variants with the same data
(other orders, representations, priors); rms excess, over the expected statistical scatter, of the variants with other data (other correlation lengths,
lattice models, observables); the errors of the critical couplings; half of the finite-size correction of the low-temperature cumulants.
"""
import json
import sys
from pathlib import Path
import numpy as np
import scaling_fit as FI
import eosfit as F

import collect as C

REFERENCE, OUTPUT = C.DATA / "table.json", C.ROOT / "build" / "simulation" / "table.json"
# variants that use the same data: their full deviation counts as systematic
SAME = ["nr=9", "nr=11", "nr=12", "third-order analytic", "priors x 3", "priors / 2", "quintic spline, 11 coef", "quintic spline, 13 coef", "map b2=1.28",
        "map b2=1.45", "ng=3,ng2=2", "ng=5,ng2=3", "third order in omega", "omega term, 1 coef, 0.01", "omega term, 3 coef, 0.01"]
# variants with other data: only the part of the deviation beyond the expected statistical scatter counts
SUB = ["xi>=4", "xi>=5", "D=0.655 alone, no omega", "D=0.655 + D=1.15", "D=0.655 + Ising", "D=1.15 + Ising only", "without higher cumulants"]
INDEP = "D=1.15 + Ising only"


def systematics(main, err, var, key="f", alt=False):
    """rms deviation of the same-data variants, and the excess of the other-data variants over their statistical scatter.
    alt=False: the rule of the quoted errors: rms of sqrt(max(d^2 - s^2, 0)), all variants.
    alt=True: only for comparison: rms of max(|d| - s, 0), without the independent fit INDEP."""
    get = (lambda v: np.asarray(v["f"])) if key == "f" else (lambda v: np.array([v["ratios"][k] for k in FI.RAT]))
    ger = (lambda v: np.asarray(v["err"])) if key == "f" else (lambda v: np.array([v["rerr"][k] for k in FI.RAT]))
    dev = [get(var[k]) - main for k in SAME if k in var]
    s1 = np.sqrt(np.mean(np.square(dev), axis=0))
    ex = []
    for k in SUB:
        if k in var and not (alt and k == INDEP):
            d = get(var[k]) - main
            sd2 = np.maximum(ger(var[k]) ** 2 - err ** 2, 0)
            ex.append(np.maximum(np.abs(d) - np.sqrt(sd2), 0) ** 2 if alt else np.maximum(d * d - sd2, 0))
    s2 = np.sqrt(np.mean(ex, axis=0)) if ex else np.zeros_like(s1)
    return s1, s2


def generic_sys(v0, e0, items):
    """v0, e0: main values and errors; items: list of (label, values, errors, same data?)"""
    s1 = np.sqrt(np.mean([(np.asarray(v) - v0) ** 2 for _, v, _, same in items if same], axis=0))
    ex = [np.maximum((np.asarray(v) - v0) ** 2 - np.abs(np.asarray(e) ** 2 - e0 ** 2), 0) for _, v, e, same in items if not same]
    return np.sqrt(s1 ** 2 + (np.mean(ex, axis=0) if ex else 0))


def fse_shift(var, get, main):
    """contribution of the finite-size correction to the systematic error: full shift if the main fit is uncorrected, half of it if it is corrected"""
    for k, w in (("with finite-size correction", 1.0), ("without finite-size correction", 0.5)):
        if k in var:
            return w * np.abs(np.asarray(get(var[k])) - main)
    return 0.0


def universality(var):
    """D=0.655 alone against D=1.15 + spin 1/2 alone: two fits without common data"""
    a, b = var.get("D=0.655 alone, no omega"), var.get(INDEP)
    if a is None or b is None:
        return None
    zs = [-10, -2, -0.5, 0.5, 1, 2, 5]
    i = [int(np.argmin(abs(FI.ZTAB - z))) for z in zs]
    d = (b["f"] - a["f"])[i]
    c = (a["cov"] + b["cov"])[np.ix_(i, i)]
    sc = np.sqrt(np.diag(c))
    x = d / sc
    chi2 = float(x @ np.linalg.solve(c / np.outer(sc, sc), x))
    return dict(meaning="f from D=1.15 + spin 1/2 minus f from D=0.655 (independent data); pull = difference / combined error", z=zs,
                difference_rel_1e4=[float(v) for v in d / a["f"][i] * 1e4], error_rel_1e4=[float(v) for v in sc / a["f"][i] * 1e4], pull=[float(v) for v in x],
                chi2=chi2, ndof=len(zs), ratio_pulls={k: float((b["ratios"][k] - a["ratios"][k]) / np.hypot(a["rerr"][k], b["rerr"][k])) for k in FI.RAT},
                ratios_D0655={k: [a["ratios"][k], a["rerr"][k]] for k in FI.RAT}, ratios_others={k: [b["ratios"][k], b["rerr"][k]] for k in FI.RAT})


def block(names, v, stat, sy):
    return {k: dict(value=float(a), stat=float(b), sys=float(c), total=float(np.hypot(b, c))) for k, a, b, c in zip(names, v, stat, sy)}


def near_zero(R, pts):
    """Taylor coefficients at z = 0 and the susceptibility maximum: global fit and independent local fits"""
    import local_taylor as LT
    f = R["f"]
    r = f["p"][:f["nr"]]
    var = R["var"]
    bn = [f"b{k}" for k in range(1, 6)]
    b0, p0 = FI.taylor_z0(r), FI.chi_peak(r)
    eb = np.std([FI.taylor_z0(q) for q in R["ps"]], axis=0, ddof=1)
    ep = np.std([FI.chi_peak(q) for q in R["ps"][:200]], axis=0, ddof=1)
    it = lambda key: [(k, var[k][key][0], var[k][key][1], k in SAME) for k in SAME + SUB if k in var]
    L = LT.main(pts)
    m = L[LT.VARS[0][0]]
    same = [k for k, _ in LT.VARS[1:] if not k.startswith("xi")]
    il = lambda a, e: [(k, L[k][a], L[k][e], k in same) for k, _ in LT.VARS[1:]]
    pn = ["z_p", "chi_max/chi(t=0)"]
    return dict(
        definition="f(z) = 1 + b1 z + b2 z^2 + b3 z^3 + ...; M = h^(1/delta) at t=0, M = (-t)^beta at coexistence; chi_max/chi(t=0) = max over t of dM/dh at fixed field h divided by its value at t=0, z_p its position",
        global_fit=dict(block(bn, b0, eb, np.hypot(generic_sys(b0, eb, it("tay")), fse_shift(var, lambda v: v["tay"][0], b0))),
                        **block(pn, p0, ep, np.hypot(generic_sys(p0, ep, it("pk")), fse_shift(var, lambda v: v["pk"][0], p0)))),
        local_fits=dict(block(bn, m["b"], m["eb"], generic_sys(m["b"], m["eb"], il("b", "eb"))), **block(pn, m["peak"], m["epeak"], generic_sys(m["peak"], m["epeak"], il("peak", "epeak")))),
        local_fit_description="D=0.655 only; b_k: polynomial of degree 7 fitted to the data with |z|<0.81; maximum: polynomial of degree 6 fitted to 1.2<=z<=2.8; B from the line h=0+, T<Tc alone; separate analytic corrections in each window",
        local_fit_chi2={k: dict(window0=[float(v["chi2"][0]), int(v["chi2"][1])], window_peak=[float(v["chi2p"][0]), int(v["chi2p"][1])]) for k, v in L.items()},
        local_fit_variants={k: dict(b=[float(x) for x in v["b"]], err_b=[float(x) for x in v["eb"]], peak=[float(x) for x in v["peak"]], err_peak=[float(x) for x in v["epeak"]]) for k, v in L.items()})


def local_common(pts, R):
    """four local expansions with common correction parameters (local_all.py); systematic error from its variants, finite-size shift from the global fit"""
    import local_all as LA
    L = LA.main(pts)
    m = L["main"]
    same = ("one degree less everywhere", "one degree more everywhere", "free omega terms", "priors / 3")
    sy = generic_sys(m["v"], m["e"], [(k, v["v"], v["e"], k in same) for k, v in L.items() if k != "main"])
    sh = fse_shift(R["var"], lambda v: [v["ratios"].get(k, 0.0) for k in LA.NM], np.array([R["n"][k] if k in FI.RAT else 0.0 for k in LA.NM], float))
    d = block(LA.NM, m["v"], m["e"], np.hypot(sy, sh))
    return dict(description="D=0.655 only, no global representation: low (h=0+ and z<=-4, polynomial of degree 6 in h/|t|^Delta, cumulants up to 4th order), high (h=0 and z>=4.2, odd polynomial), |z|<0.81 (degree 7), "
                "1.2<=z<=2.8 (degree 6), with one common set of nonlinear scaling fields and analytic background", values=d, chi2=m["chi2"], ndata=int(sum(a[1] for a in m["chi"].values())), npar=int(m["npar"]),
                chi2_per_window=m["chi"], corrections={k: [float(a), float(b)] for k, (a, b) in m["corr"].items()},
                variants={k: dict(chi2=float(v["chi2"]), values=dict(zip(LA.NM, map(float, v["v"]))), errors=dict(zip(LA.NM, map(float, v["e"])))) for k, v in L.items()})


def compare(name):
    A, D = (json.loads(Path(p).read_text(encoding="utf-8")) for p in (REFERENCE, name))
    a, b = (np.array([[r[k] for k in ("z", "f", "stat", "sys", "total")] for r in q["table"]]) for q in (A, D))
    print("f(z): largest relative difference %.1e; largest difference in units of the total error %.4f" % (np.max(np.abs(b[:, 1] / a[:, 1] - 1)), np.nanmax(np.abs(b[:, 1] - a[:, 1]) / np.where(a[:, 4] > 0, a[:, 4], np.nan))))
    s = a[:, 4] > 1e-12
    print("total error, new/stored: %.4f ... %.4f" % ((b[s, 4] / a[s, 4]).min(), (b[s, 4] / a[s, 4]).max()))
    print("chi^2 %.2f / %d (stored %.2f / %d)" % (D["chi2"], D["ndof"], A["chi2"], A["ndof"]))
    for group in ("ratios", "free_energy_ratios"):
        for k in A[group]:
            print("%-5s %.6f(%.6f)   stored %.6f(%.6f)" % (k, D[group][k]["value"], D[group][k]["total"], A[group][k]["value"], A[group][k]["total"]))


def free_energy_block(R):
    """A+/A- (U0) and R_c = alpha A+ C+/B^2 by the full error rule; the statistical errors of the variants are scaled with those of f(z)"""
    var, nr, s0 = R["var"], R["f"]["nr"], R["fb"][:, 0].std(0, ddof=1)[24:37]
    v0 = FI.free_energy(R["f"]["p"][:nr])
    e0 = np.std([FI.free_energy(q) for q in R["ps"]], axis=0, ddof=1)
    scale = lambda k: np.sqrt(np.mean((np.asarray(var[k]["err"])[24:37] / s0) ** 2))
    sy = generic_sys(v0, e0, [(k, var[k]["fe"], e0 * scale(k), k in SAME) for k in SAME + SUB if k in var])
    sb = np.sqrt(sum((np.asarray(var[k]["fe"]) - v0) ** 2 for k in ("beta_c(0.655) + 1 sigma", "beta_c free within errors") if k in var))
    return block(("U0", "Rc"), v0, e0, np.sqrt(sy ** 2 + sb ** 2 + fse_shift(var, lambda v: v["fe"], v0) ** 2))


def main():
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    R = FI.main()
    f, fv, fb, var = R["f"], R["fv"], R["fb"], R["var"]
    cov = np.cov(fb[:, 0].T)
    es = np.sqrt(np.diag(cov))
    s1, s2 = systematics(fv, es, var)
    sb = np.sqrt(sum((var[k]["f"] - fv) ** 2 for k in ("beta_c(0.655) + 1 sigma", "beta_c free within errors") if k in var))
    sf = fse_shift(var, lambda v: v["f"], fv)
    sys_ = np.sqrt(s1 ** 2 + s2 ** 2 + sb ** 2 + sf ** 2)
    tot = np.sqrt(es ** 2 + sys_ ** 2)
    rat, re = np.array([R["n"][k] for k in FI.RAT], float), np.array([R["rerr"][k] for k in FI.RAT])
    r1, r2 = systematics(rat, re, var, "r")
    rf = fse_shift(var, lambda v: [v["ratios"][k] for k in FI.RAT], rat)
    # as in the table, the error of beta_c enters the ratios through the variant with the same data
    full = lambda x: np.broadcast_to(x, fv.shape).tolist()
    d = dict(normalization="M = h^(1/delta) f(z), z = t h^(-1/Delta), units f(0) = 1 and f(z -> -infinity) = (-z)^beta; t > 0 is the disordered phase",
             exponents=dict(beta=F.BETA, delta=F.DEL, Delta=F.GAP, gamma=F.GAM, nu=F.NU, omega=F.OMEGA), chi2=float(f["chi2"]), ndof=int(f["ndof"]), chi2_per_model=f["chi"],
             table=[dict(z=float(z), f=float(a), stat=float(b), sys=float(c), total=float(e), df_dz=float(p), f_chi=float(q)) for z, a, b, c, e, p, q in zip(FI.ZTAB, fv, es, sys_, tot, R["fp"], R["fc"])],
             covariance_stat=cov.tolist(), sys_same_data=full(s1), sys_subsets=full(s2), sys_beta_c=full(sb), sys_finite_size=full(sf),
             ratios=block(FI.RAT, rat, re, np.sqrt(r1 ** 2 + r2 ** 2 + rf ** 2)), free_energy_ratios=free_energy_block(R), near_zero=near_zero(R, R["pts"]), local_expansions=local_common(R["pts"], R),
             universality_test=universality(var), variants={k: dict(chi2=v["chi2"], ndof=v["ndof"], ratios=v["ratios"], ratio_errors=v["rerr"], dev_1e4=[float(x) for x in (v["f"] / fv - 1) * 1e4]) for k, v in var.items()})
    OUTPUT.write_text(json.dumps(d, indent=1), encoding="utf-8", newline="\n")
    print("written", OUTPUT.relative_to(C.ROOT))
    if REFERENCE.exists():
        compare(OUTPUT)


if __name__ == "__main__":
    compare(sys.argv[2]) if "--compare" in sys.argv else main()
