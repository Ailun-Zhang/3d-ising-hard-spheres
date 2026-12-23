"""Gap exponent of the Ising class for 2 < d < 4 from the critical point of the gas of critical droplets.

In d dimensions w ~ R^(d-1) and the Yang-Lee edge lies at arg R = pi (Delta - 3/2).  The condition

    i z(R) d_c^d = Y_c(d)

is solved for complex R.  Weight z of a droplet: phi^4 theory to one loop - action s(j) and determinant of the droplet solved at complex field, d translations, one
negative mode, dimensional regularization with counterterms; contact d_c: attraction of smooth walls from the tail of the solved droplet.  The only input that
belongs to the critical point is the tension  Sigma xi^(d-1)  as a function of d: exact in d = 2, simulation in d = 3, epsilon expansion at d = 4.  No exponent
is put in.  The table also contains the result for hard contact, d_c = 2R.

    python calculations/dimensions/gap_exponent.py              table of the stored results against the known exponents
    python calculations/dimensions/gap_exponent.py --run 2.5 3  solves for these dimensions (3 s each) -> build/dimensions/gap_exponent.csv
    python calculations/dimensions/gap_exponent.py --all        all dimensions of the table (1 min)
"""
import csv
import sys
from functools import lru_cache
from math import gamma, log, pi
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import gammaln

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.dimensions import hard_spheres
from critical_droplets.solver.bubble import bubble
from critical_droplets.solver.inputs import DATA, low_priority, output

DIMENSIONS = [2.05, 2.1, 2.15, 2.2, 2.25, 2.3, 2.35, 2.4, 2.45, 2.5, 2.55, 2.6, 2.65, 2.7, 2.75, 2.8, 2.85, 2.9, 2.95, 3.0, 3.125, 3.25, 3.375, 3.5, 3.625, 3.75, 3.9, 3.95]


# ------------------------------------------------------------------------------------------------------------ inputs as functions of d
def ball(d):
    return pi**(d / 2) / gamma(1 + d / 2)


@lru_cache
def critical_activity(d):
    """Y_c(d)"""
    return float(hard_spheres.critical_point(d)[0][0])


_constants = {}


def one_loop_constants(d):
    """phi^4 theory at m = 1, coupling u, dimensional regularization:  u_R/u = 1 + cu u,  m_R^2 = 1 + cm u,  Sigma = (2/u)(1 + s1 u),
    Sigma xi^(d-1) = (2/u_R)(1 - kappa u_R),  j = j_R (1 + rho u_R)"""
    if d not in _constants:
        T = gamma(1 - d / 2) / (4 * pi)**(d / 2)
        B0, D = (1 - d / 2) * T, d - 1
        cm = -T - 1.5 * B0 - B0 * (4 - d) / 8
        cu = 2 * T + 1.5 * B0 + d / 2 * cm

        def f(k):                                                                   # fluctuations of a flat wall with momentum k
            q = np.sqrt(1 + k * k)
            return k**(D - 1) * (np.log((q - 1) / (q + 1) * (2 * q - 1) / (2 * q + 1)) + 3 / q)
        K = 200.
        I = quad(f, 0, 1, limit=200)[0] + quad(f, 1, 20, limit=200)[0] + quad(f, 20, K, limit=400)[0]
        I += -0.75 * K**(D - 3) / (3 - D) + 0.75 * 1.5 * K**(D - 5) / (5 - D) - 33 / 80 * K**(D - 5) / (5 - D)
        s1 = (-3 * T + 0.5 * 2 * pi**(D / 2) / gamma(D / 2) / (2 * pi)**D * I) / 2
        _constants[d] = dict(cm=cm, cu=cu, s1=s1, kappa=-(cu + s1 - D / 2 * cm), rho=s1 + T / 2 + cm / 2)
    return _constants[d]


def tension(d):
    """Sigma xi^(d-1), second-moment correlation length: ln(epsilon Sigma xi^(d-1)) as a cubic in epsilon = 4 - d with the value and slope of the epsilon
    expansion at d = 4, the simulation in d = 3, and the exact value in d = 2"""
    def slope(e):
        q, S = one_loop_constants(4 - e), (4 * pi)**(e / 2) * np.exp(-np.euler_gamma * e / 2)
        return -17 / 27 + log(S) / e + (16 * pi**2 * (q['s1'] - 1.5 * q['cm']) / S - 3 / e) / 3
    c1, l0, l1, l2 = 2 * slope(0.01) - slope(0.02), log(3 / (8 * pi**2)), log(0.1024), log(2 * 0.3161)
    a, c = np.linalg.solve([[1, 1], [4, 8]], [l1 - l0 - c1, l2 - l0 - 2 * c1])
    e = 4 - d
    return np.exp(l0 + c1 * e + a * e * e + c * e**3) / e


# ------------------------------------------------------------------------------------------------------ determinant of a droplet at complex field
def degeneracy(l, d):
    return np.where(l == 0, 1.0, (2 * l + d - 2) * np.exp(gammaln(l + d - 2 + (l == 0)) - gammaln(l + 1) - gammaln(d - 1)))


def partial_waves(B, lmax, h):
    """ratios of the regular solutions with and without the droplet at the outer end, l = 0 ... lmax, on the ray X = turn x; for l = 1 the reduced one"""
    d, M = B.d, int(np.ceil(B.L / h))
    x = np.linspace(0, B.L, M + 1)
    h, X = B.L / M * B.turn, x * B.turn
    n = len(B.x) - 1
    w = (-1.)**np.arange(n + 1)
    w[[0, -1]] *= .5
    f = np.empty(M + 1, complex)
    for i in range(0, M + 1, 2000):                                                 # barycentric interpolation from the Chebyshev nodes
        distance = x[i:i + 2000, None] - B.x[None]
        hit = np.abs(distance) < 1e-14
        distance[hit] = 1.
        q = w / distance
        v = (q @ B.f) / q.sum(1)
        r, c = np.where(hit)
        v[r] = B.f[c]
        f[i:i + 2000] = v
    dV, m = 1.5 * (f * f - B.meta**2), B.mass
    z = m * X
    z[0] = 1.
    q, r = np.zeros(M + 1, complex), np.empty((lmax + 1, M + 1), complex)            # ratio of Bessel functions by continued fraction
    for k in range(int(lmax + 60 + 1.5 * np.abs(z).max()), -1, -1):
        q = 1 / ((2 * k + d) / z + q)
        if k <= lmax:
            r[k] = q
    r, l = r.T, np.arange(lmax + 1)
    T0, T1 = np.ones(lmax + 1, complex), 1 + h * h * dV[0] / (2 * (2 * l + d))
    e = (r[:, 1] + z * (1 - (d + 1) * r[:, 1] / z - r[:, 1]**2)) / m
    y0 = y1 = 0j                                                                    # derivative with respect to the mass for l = 1 (translations)
    for i in range(1, M):
        c = ((l + (d - 1) / 2) / X[i] + m * r[i]) * h
        T2 = (T1 * (2 + h * h * dV[i]) - T0 * (1 - c)) / (1 + c)
        y0, y1 = y1, (y1 * (2 + h * h * dV[i]) - y0 * (1 - c[1]) - h * h * e[i] * (T2[1] - T0[1]) / (2 * h)) / (1 + c[1])
        T0, T1 = T1, T2
    T1 = T1.copy()
    T1[1] = y1
    return T1


def ln_determinant(B):
    """ln(det'/det_0) in dimensional regularization; the first Born term of each partial wave is subtracted (its sum vanishes)"""
    d, lmax = B.d, int(max(60, 7 * abs(B.R) + 40))
    logs = []
    for k in range(3):
        s = partial_waves(B, lmax, 0.04 / 2**k)
        s[0] = -s[0]                                                                # one negative mode
        a = np.log(s)
        for i in range(lmax - 1, 1, -1):                                            # continuous branch of the logarithm in l
            a[i] -= 2j * pi * np.round((a[i] - a[i + 1]).imag / (2 * pi))
        logs.append(a)
    first, second = (4 * logs[1] - logs[0]) / 3, (4 * logs[2] - logs[1]) / 3
    ln_T = (16 * second - first) / 15
    X, W = B.X, B.W * B.turn
    V, V0 = (3 * B.f**2 - 1) / 2, (3 * B.meta**2 - 1) / 2
    I1, I3 = np.sum(W * X * (V - V0)), np.sum(W * X**3 * (V * V - V0 * V0))
    l = np.arange(lmax + 1)
    nu, g = l + d / 2 - 1, degeneracy(l, d)
    with np.errstate(divide='ignore', invalid='ignore'):
        t = ln_T - I1 / (2 * nu)
    total = g[0] * t[0] + d * ln_T[1] - g[1] * I1 / (2 * nu[1]) + np.sum(g[2:] * t[2:])
    high = l > 0.5 * lmax
    s = nu[high][0]
    c = np.linalg.lstsq(np.stack([(nu[high] / s)**-p for p in (5., 7., 9.)], 1).astype(complex), t[high] + I3 / 8 / nu[high]**3, rcond=None)[0]
    top = 20000
    beyond = np.arange(lmax + 1, top + 1)

    def tail(p):
        return np.sum(degeneracy(beyond, d) * (beyond + d / 2 - 1)**-p) + 2 / gamma(d - 1) * (top + 0.5 + d / 2 - 1)**(d - 1 - p) / (p + 1 - d)
    return total - I3 / 8 * tail(3.) + sum(a * s**p * tail(p) for a, p in zip(c, (5., 7., 9.)))


# ------------------------------------------------------------------------------------------------------------------------- critical point
_weights = {}


def ln_activity(d, R, Rs, attraction=True):
    B = bubble(d, R)
    key = (d, complex(np.round(R, 11)))
    if key not in _weights:
        s, _, js1 = B.action()
        _weights[key] = s, js1, ln_determinant(B)
    s, js1, ln_det = _weights[key]
    S, q = 1.5 * Rs * s, one_loop_constants(d)
    ln_z = 0.5j * pi - S + d / 2 * np.log(S / (2 * pi)) - 3 * ((q['kappa'] + q['cu']) * s + q['rho'] * js1) - 0.5 * ln_det
    return ln_z + (np.log(B.excluded_volume(Rs)) if attraction else d * np.log(2 * R))


def edge(d, guess, attraction=True, tolerance=1e-7):
    """complex radius at which the gas of droplets is critical"""
    Rs, target = tension(d), np.log(-critical_activity(d)) - 1j * pi
    f = lambda R: ln_activity(d, R, Rs, attraction) - target
    a, b = guess, guess * 1.01
    fa, fb = f(a), f(b)
    for _ in range(30):
        c = b - fb * (b - a) / (fb - fa)
        c = b + 0.25 * (c - b) / abs(c - b) if abs(c - b) > 0.25 else c
        a, fa, b = b, fb, c
        fb = f(b)
        if abs(b - a) < tolerance:
            return b
    raise RuntimeError('no solution at d = %g' % d)


# ------------------------------------------------------------------------------------------------------------------- known exponents
def known(d):
    """beta and Delta: interpolation of the numerical conformal bootstrap in 2 < d < 4 (A. Cappelli, L. Maffi, S. Okuda, JHEP 01 (2019) 161; C. Bonanno et al.,
    JHEP 02 (2023) 199; d = 3: arXiv:2612.29505), exact in d = 2 and at first orders of epsilon = 4 - d"""
    table = {3.75: (.8757175, 1.83948), 3.5: (.753398, 1.68868), 3.25: (.633883, 1.54639), 3.0: (.5181488, 1.412625), 2.75: (.407465, 1.2887), 2.5: (.30341, 1.17625), 2.25: (.20822, 1.0784),
             2.2: (.19053, 1.06095), 2.1: (.15663, 1.0286), 2.0: (.125, 1.)}
    e = np.array([4 - x for x in table] + [0.])
    s = np.array([(v[0] - (x - 2) / 2) / (4 - x)**2 for x, v in table.items()] + [1 / 108])
    t = np.array([(v[1] - 2 + 2 * (4 - x) / 3) / (4 - x)**2 for x, v in table.items()] + [19 / 162])
    w = np.array([1e4 if x in (2., 3.) else (4 - x)**2 * 50 for x in table] + [1e4])
    y = 4 - d
    ds, de = (d - 2) / 2 + y * y * np.polyval(np.polyfit(e - 1, s, 7, w=w), y - 1), 2 - 2 * y / 3 + y * y * np.polyval(np.polyfit(e - 1, t, 7, w=w), y - 1)
    return ds / (d - de), (d - ds) / (d - de)


def start(d):
    """stored solution nearest to d: with the attraction of the walls, and for hard contact"""
    r = min(csv.DictReader(open(DATA / 'dimensions' / 'gap_exponent.csv')), key=lambda q: abs(float(q['d']) - d))
    return [float(r['abs_R']) * np.exp(1j * pi * (float(r[k]) - 1.5)) if r[k] else None for k in ('Delta', 'Delta_hard_contact')]


def run(dimensions):
    low_priority()
    with open(output('dimensions/gap_exponent.csv'), 'w', newline='') as f:
        out = csv.writer(f, lineterminator='\n')
        out.writerow(('d', 'tension', 'Delta', 'abs_R', 'Delta_hard_contact'))
        for d in dimensions:
            R, H = (edge(d, r, attraction) if r else None for r, attraction in zip(start(d), (True, False)))
            row = [d, '%.4f' % tension(d), '%.5f' % (1.5 + np.angle(R) / pi), '%.3f' % abs(R)]
            out.writerow(row + ['%.5f' % (1.5 + np.angle(H) / pi) if H else ''])                # hard contact: no isolated solution close to d = 2
            f.flush()
            print('d = %.3f: Sigma xi^(d-1) = %s, Delta = %s, |R| = %s xi;  known Delta = %.5f' % (*row, known(d)[1]), flush=True)


if __name__ == '__main__':
    if '--all' in sys.argv:
        run(DIMENSIONS)
    elif '--run' in sys.argv:
        run([float(v) for v in sys.argv[sys.argv.index('--run') + 1:]])
    else:
        rows, worst, hard, phase = list(csv.DictReader(open(DATA / 'dimensions' / 'gap_exponent.csv'))), 0, 0, 0
        print('   d     Sigma xi^(d-1)   Delta (droplets)   known     difference   hard contact')
        for r in rows:
            d, D, D0 = float(r['d']), float(r['Delta']), known(float(r['d']))[1]
            h = float(r['Delta_hard_contact']) - D0 if r['Delta_hard_contact'] else np.nan
            if d >= 2.1:
                worst, hard, phase = max(worst, abs(D - D0)), np.nanmax([hard, abs(h)]), np.nanmax([phase, (d - 1) * abs(h)])
            print('%.3f       %s         %.5f       %.5f    %+.4f      %+.4f' % (d, r['tension'], D, D0, D - D0, h))
        print('largest deviation for d >= 2.1: %.4f with the attraction of the walls, %.4f for hard contact at 2R, which is %.3f in arg w/pi = (d-1)(Delta - 3/2)' % (worst, hard, phase))
