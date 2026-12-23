"""Lifetime of the false vacuum of the Ising model in a transverse field on the square lattice,

    H = -J sum Z Z - g sum X - h sum Z,      J = 1,  critical point g_c = 3.04433.

Static quantities at h = 0 from a cluster simulation in continuous imaginary time (tfim.c): magnetization m and susceptibility chi per site, correlation length xi,
velocity v, and the energy eps per length of a straight domain wall.  eps follows from the ratio of the partition functions with periodic and antiperiodic
boundaries, L = 16, by integration of its derivative over g from the disordered phase (g = 3.3):

    -ln(Z_a/Z_p) + ln L + ln(eps/v)/2 - 0.3916 + 1/(4 eps L beta) = eps L beta.

Rate per site, with the measured wall energy in place of the universal amplitudes,

    Gamma = v A(w) (a_lat/a)^1.4 w^(8/3) e^(-w)/(2R)^3,     w = (4 pi/3) eps^3/(v m^2 h^2),   R = eps/(m h),   a_lat = (4 pi/3) eps^3 chi^2/(v m^4),

A(w) from the equation of state (calculations/droplets/decay/imaginary_part.py).
For g -> g_c this is the law of calculations/droplets/decay/rate.py.  The power 1.4 is the correction of the prefactor found in the count of droplets on the cubic lattice.

    python calculations/droplets/quantum_lattice/amplitudes.py          2 s; data/quantum_lattice/blocks.npz: averages over 200 sweeps
"""
import re
import sys
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.inputs import DATA, NUMBERS, barrier

BETA = {12: 4.0, 16: 5.3333, 24: 8.0, 32: 10.6667}                                 # inverse temperature of the lattices
G_C, V_C = 3.04433, (3.323, 0.033)                                                 # critical point: arXiv:2005.10066; velocity there: M. Schuler et al., Phys. Rev. Lett. 117, 210401 (2016)


def number(w):
    """A(w), number of critical droplets in the metastable state"""
    q = NUMBERS['droplet_number']
    return np.exp(CubicSpline(q['w'], np.log(q['A']))(w))


def load():
    data = np.load(DATA / 'quantum_lattice' / 'blocks.npz')
    return {(float(k[1]), int(k[2]), k[3]): data[name] for name in data.files for k in [re.match(r'g([\d.]+)_L(\d+)_(\w+)', name)]}


def bulk(blocks, L):
    """m, chi, xi, v of one lattice with jackknife errors"""
    n, b = min(len(blocks), 40), BETA[L]

    def estimate(x):
        m = x[:, 0].mean()
        chi, Gx, Gt = x[:, 2].mean() - b * L * L * m * m, x[:, 5].mean(), x[:, 6].mean()
        return np.array([m, chi, (chi / Gx - 1) / (2 * np.sin(np.pi / L))**2, (chi / Gt - 1) / (2 * np.pi / b)**2])         # xi^2 and (xi/v)^2 from the smallest momenta
    f = estimate(blocks)
    C = (n - 1) * np.cov(np.array([estimate(np.delete(blocks, i, axis=0)) for i in np.array_split(np.arange(len(blocks)), n)]).T, bias=True)
    e, (xi, xt) = np.sqrt(np.diag(C)), np.sqrt(np.maximum(f[2:], 1e-9))
    v = xi / xt
    return f[0], e[0], f[1], e[1], xi, e[2] / 2 / xi, v, v / 2 * np.sqrt(C[2, 2] / f[2]**2 + C[3, 3] / f[3]**2 - 2 * C[2, 3] / f[2] / f[3])


def average(x, e):
    w = 1 / np.array(e)**2
    return (w * x).sum() / w.sum(), w.sum()**-0.5


def static_quantities():
    """g -> dictionary of (value, error)"""
    S = load()
    B = {}
    for (g, L, kind), blocks in sorted(S.items()):
        if kind == 'periodic' and g < 2.95:
            B.setdefault(g, []).append(bulk(blocks, L))
    # velocity: straight line in g through the measured values and the value at the critical point
    rows = np.array([(g, b[6], max(b[7], 0.12)) for g in B if g > 1.9 for b in B[g]] + [(G_C, *V_C)])
    X, W = np.column_stack([np.ones(len(rows)), rows[:, 0] - 2.8]), np.diag(1 / rows[:, 2]**2)
    cov = np.linalg.inv(X.T @ W @ X)
    line = cov @ X.T @ W @ rows[:, 1]
    velocity = lambda g: (float(np.array([1, g - 2.8]) @ line), max(float(np.sqrt(np.array([1, g - 2.8]) @ cov @ [1, g - 2.8])), 0.05))
    # domain wall: derivative of ln(Z_a/Z_p) with respect to g from the number of spin flips
    L, b = 16, BETA[16]
    gs = sorted(g for g, size, kind in S if size == L and kind == 'antiperiodic')
    n = {(g, k): (x.mean(), x.std(ddof=1) / np.sqrt(len(x))) for g in gs for k in ('periodic', 'antiperiodic') for x in [S[g, L, k][:, -1]]}
    D = np.array([(n[g, 'antiperiodic'][0] - n[g, 'periodic'][0]) / g for g in gs])
    E = np.array([np.hypot(n[g, 'antiperiodic'][1], n[g, 'periodic'][1]) / g for g in gs])
    rng, spline = np.random.default_rng(1), CubicSpline(gs, D)
    replicas = [CubicSpline(gs, D + E * rng.normal(size=len(E))) for _ in range(400)]
    out = {}
    for g in B:
        F = float(spline.integrate(g, gs[-1]))
        if F < 3:
            continue
        v, dv = velocity(g)
        wall = brentq(lambda e: e * L * b - (F + np.log(L) + 0.5 * np.log(e / v) - 0.3916 + 0.25 / (e * L * b)), 0.03, 5)
        dwall = np.std([r.integrate(g, gs[-1]) for r in replicas]) / (L * b)
        m, chi, xi = (average(np.array([r[i] for r in B[g]]), [r[i + 1] for r in B[g]]) for i in (0, 2, 4))
        a = 4 * np.pi / 3 * wall**3 * chi[0]**2 / (v * m[0]**4)
        out[g] = dict(m=m, chi=chi, xi=xi, v=(v, dv), wall=(wall, dwall), a_lat=(a, a * np.sqrt((3 * dwall / wall)**2 + (2 * chi[1] / chi[0])**2 + (dv / v)**2)))
    return out


def decay(s, w):
    """field h, radius R, rate per site and its error as a factor, at the barrier w"""
    m, v, wall = s['m'][0], s['v'][0], s['wall'][0]
    h = np.sqrt(4 * np.pi / 3 * wall**3 / (v * m * m * w))
    R = wall / (m * h)
    error = np.exp(np.hypot(w * np.hypot(3 * s['wall'][1] / wall, s['v'][1] / v), 0.3))                # wall energy and velocity in w; 0.3 in the logarithm of the prefactor
    return h, R, v * number(w) * (s['a_lat'][0] / barrier()[0])**1.4 * w**(8 / 3) * np.exp(-w) / (2 * R)**3, error


if __name__ == '__main__':
    S = static_quantities()
    print('  g      m            chi          xi          eps          v          a_lat')
    for g, s in S.items():
        print('%.2f   ' % g + '  '.join('%.*f(%.*f)' % (k, s[q][0], k, s[q][1]) for q, k in (('m', 4), ('chi', 3), ('xi', 2), ('wall', 4), ('v', 2), ('a_lat', 4))))
    print('  g      h       w    R     rate per site   (factor)   lifetime of 32 x 32 spins   T_x = 3v/8R')
    for g in (2.6, 2.7, 2.8, 2.9):
        for w in (10, 12, 16, 20):
            h, R, rate, error = decay(S[g], w)
            print('%.2f   %.4f   %2d   %4.1f     %.2e       (%.1f)           %-8.3g                   %.2f' % (g, h, w, R, rate, error, 1 / (1024 * rate), 3 * S[g]['v'][0] / (8 * R)))
