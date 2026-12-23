"""Density of droplets in the three-dimensional Ising model at zero field, from the distribution of the magnetization in finite boxes.

Data: ln P(M) of 14 periodic boxes (six couplings below T_c, L = 39 ... 120) down to weights e^(-300), measured with the program drop.c by umbrella sampling in
M and joined; 8 to 24 jackknife replicas each (data/droplet_count/distributions.npz).  In the ordered phase

    P(M) = P_b(M) + V Int dmu rho(mu) P_b(M + mu),        rho = C(w) rho_0(mu),

P_b is the distribution of the phase without a large droplet.  It is obtained from the same box: polynomial of degree 8 for ln P_b in the region where
the droplets contribute less than 10 per cent.  In the boxes with L Sigma^(1/2) = 8.2 its continuation to smaller M comes from a smaller box (free energy
of the homogeneous phase per site).  C(w) follows for each M; bins are kept where the droplet dominates, is far from the bulk peak in the integral
over mu, and is smaller than a cylinder.  Each box is reduced to at most five points with their covariance.

    python calculations/droplets/count/density.py --box box_0.236025_48     one box (3 s), compared with data/droplet_count/points.json
    python calculations/droplets/count/density.py 2                 all boxes and all variations of the reduction with 2 processes (4 min) -> build/droplet_count/points.json
"""
import json
import sys
from pathlib import Path

import numpy as np
from numpy.polynomial import polynomial as P

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.inputs import DATA, low_priority, output
from critical_droplets.solver.ising_lattice import SIGMA, barrier, ln_rho0, magnetization, radius

LARGE = dict(bulk=0.003, separation=8.0, cylinder=6.0, size=0.30)                  # cuts of the boxes with L Sigma^(1/2) > 9 ...
SMALL = dict(bulk=0.003, separation=5.0, cylinder=4.8, size=0.30)                  # ... and = 8.2
VARIATIONS = {                                                                     # degree of the bulk polynomial, number of points, cuts (large, small)
    'standard': (8, 5, {}, {}),
    'tighter cuts': (8, 5, dict(separation=12.0, cylinder=7.0), dict(separation=5.5, cylinder=5.0)),
    'looser cuts': (8, 5, dict(separation=6.0, cylinder=5.0, bulk=0.01), dict(separation=4.5, cylinder=4.4, bulk=0.006)),
    'R/L < 0.28': (8, 5, dict(size=0.28), {}),
    '3 points': (8, 3, {}, {}),
    '8 points': (8, 8, {}, {}),
    'degree 7': (7, 5, {}, {}),
    'degree 9': (9, 5, {}, {}),
}


class Box:
    def __init__(self, name, data):
        self.name = name
        self.M, self.lnP = data[name + '.M'], data[name + '.lnP']
        self.beta, self.L, self.V, self.dM, self.runs, self.windows, self.entries = data[name + '.run']
        self.replicas = self.lnP + data[name + '.jackknife'].astype(float) if name + '.jackknife' in data else None
        self.sigma, self.m = SIGMA[round(float(self.beta), 6)][0], magnetization(self.beta)
        self.chi = 4.77 * self.m**2 * (0.0975 / self.sigma)**1.5                    # estimate of the susceptibility, sets scales only
        self.small = self.L * np.sqrt(self.sigma) < 9
        self.bulk = 'bulk_%.6f' % self.beta


def decompose(box, lnP, error, degree=8, limit=0.1, C=0.1, continuation=None):
    """one distribution -> C(w) for every bin of M.  error: statistical error of ln P, used as weight only"""
    M, V, m, sigma, dM = box.M, box.V, box.m, box.sigma, box.dM
    top, width = np.argmax(np.where(M > 0.8 * m * V, lnP, -1e300)), np.sqrt(V * box.chi)
    near = abs(M - M[top]) < width
    c = np.polyfit((M[near] - M[top]) / width, lnP[near], 2)
    M0, width = M[top] - c[1] / (2 * c[0]) * width, width / np.sqrt(-2 * c[0])      # position and width of the bulk peak
    x = (M - M0) / width
    mu = np.arange(1, int(2 * m * 4 * np.pi / 3 * (0.42**3 * V) / dM) + 1) * dM
    R = radius(mu, m)
    w, ln_weight = barrier(R, sigma), ln_rho0(mu, m, sigma) + np.log(V * dM)
    ln_C, ln_droplets, previous = np.log(C), np.full(len(M), -np.inf), None
    left, column = np.where(x < 0)[0], np.arange(len(mu))
    for step in range(12):
        # bulk: polynomial for ln(P - droplets) from the peak down to the point where the droplets reach the limit
        below = np.where((x < 0) & (np.exp(np.minimum(ln_C + ln_droplets - lnP, 0)) > limit))[0]
        lowest = M0 - 3 * width if step == 0 else M[below.max()] if len(below) else M0 - 4 * width
        s = (M > lowest) & (x < 2.3)
        y = np.log(np.maximum(np.exp(lnP[s]) - np.exp(np.minimum(ln_C + ln_droplets[s], lnP[s] - 0.1)), 1e-300))
        p = P.polyfit(x[s], y, degree, w=1 / np.sqrt(error[s]**2 + 0.004**2))
        lo, hi = x[s].min(), max(x[s].max(), 1.0)
        slope_lo, slope_hi = P.polyval(lo, P.polyder(p)), P.polyval(hi, P.polyder(p))

        def ln_bulk(z):
            """outside the range of the fit: tangent and parabola, or the continuation from the smaller box"""
            if continuation is None:
                low = np.where(z < lo, slope_lo * (z - lo) - 0.5 * (z - lo)**2, 0)
            else:
                low = np.where(z < lo, continuation((M0 + width * np.minimum(z, lo)) / V, V) - continuation((M0 + width * lo) / V, V), 0)
            return P.polyval(np.clip(z, lo, hi), p) + low + np.where(z > hi, slope_hi * (z - hi) - 0.5 * (z - hi)**2, 0)
        z = np.linspace(lo - 8, hi + 8, 20001)
        norm = np.log(np.trapezoid(np.exp(ln_bulk(z)), z) * width)
        ln_b, ln_p = ln_bulk(x) - norm, lnP - norm
        # integral over mu: from the minimum of the integrand between mu = 0 and the peak of the droplet
        I = ln_weight + ln_bulk(x[left, None] + mu / width) - norm
        d = np.diff(I, axis=1)
        up = (d[:, :-1] > 0) & (d[:, 1:] <= 0)
        peak = np.where(up.any(1), up.shape[1] - np.argmax(up[:, ::-1], 1), 0)
        start = np.argmin(np.where(column <= peak[:, None], I, np.inf), 1)
        good = (peak >= 4) & (peak - start >= 3)
        J, i, peak, start = I[good], left[good], peak[good], start[good]
        J = np.where(column >= start[:, None], J, -np.inf)
        largest = J.max(1)
        q = np.exp(J - largest[:, None])
        total = q.sum(1)
        ln_I, inverse_w, separation, size = (np.full(len(M), np.nan) for _ in range(4))
        ln_I[i], inverse_w[i] = largest + np.log(total), (q / w).sum(1) / total
        separation[i], size[i] = I[good][np.arange(len(i)), peak] - I[good][np.arange(len(i)), start], R[peak] / V**(1 / 3)
        excess = np.exp(np.minimum(ln_p, 700)) - np.exp(np.minimum(ln_b, 700))
        with np.errstate(divide='ignore', invalid='ignore'):
            ln_Ceff = np.where(excess > 0, np.log(np.maximum(excess, 1e-300)), np.nan) - ln_I
        fraction = np.exp(ln_b - ln_p)
        t = np.where(np.isfinite(ln_Ceff) & (fraction < 0.1) & (separation > 1.0))[0]
        if len(t) < 5:
            break
        t = t[np.argsort(-M[t])][:max(5, len(t) // 5)]                              # value next to the bulk region: used in the subtraction there
        ln_C, ln_droplets = np.median(ln_Ceff[t]), np.where(np.isfinite(ln_I), ln_I + norm, -np.inf)
        if step > 3 and abs(ln_C - previous) < 1e-5:
            break
        previous = ln_C
    # upper bound of the bulk fraction: ln P_b is concave, so a chord continued beyond its end lies above it
    a, b = P.polyval(lo, p), P.polyval(lo + 1, p)
    bound = np.where(x < lo, np.exp(np.minimum(a + (b - a) * (x - lo) - lnP, 5.0)), 1.0)
    return dict(ln_Ceff=ln_Ceff, inverse_w=inverse_w, fraction=fraction if continuation else bound, separation=separation, size=size, C=np.exp(ln_C), M0=M0, width=width, lo=lo, p=p)


class HomogeneousPhase:
    """ln P_b as a function of M/V for any volume from a smaller box:  ln P_b = -V f(phi) + ln(f''(phi))/2 + const"""

    def __init__(self, box):
        c = decompose(box, box.lnP, np.full(len(box.M), 0.01))
        self.V, self.M0, self.width, self.lo, self.p = box.V, c['M0'], c['width'], c['lo'], c['p']
        x = np.linspace(self.lo, 2.3, 300)
        y = P.polyval(x, self.p)
        f = -y
        for _ in range(8):
            q = P.polyfit(x, f, 5)
            f = 0.5 * np.log(np.maximum(P.polyval(x, P.polyder(q, 2)), 0.1)) - y
        self.curvature = P.polyder(q, 2)

    def __call__(self, phi, V):
        x = (np.asarray(phi) * self.V - self.M0) / self.width
        inside = np.clip(x, self.lo, 2.3)
        y = P.polyval(inside, self.p) + np.where(x < self.lo, (P.polyval(self.lo + 1, self.p) - P.polyval(self.lo, self.p)) * (x - self.lo), 0)
        half_ln = 0.5 * np.log(np.maximum(P.polyval(inside, self.curvature), 0.1))
        return V / self.V * (y - half_ln) + half_ln


def analyse(name, degree=8):
    """C(w) for every bin: central value and jackknife replicas"""
    data = np.load(DATA / 'droplet_count' / 'distributions.npz')
    box = Box(name, data)
    continuation = HomogeneousPhase(Box(next(k[:-2] for k in data.files if k.startswith(box.bulk) and k.endswith('.M')), data)) if box.small else None
    J, B = box.replicas, len(box.replicas)
    peak = abs(box.M - box.M[np.argmax(box.lnP)]) < 0.5 * np.sqrt(box.V * box.chi)
    D = J - J[:, peak].mean(1, keepdims=True)
    error = np.maximum(np.sqrt((B - 1) * D.var(0)), 1e-4)
    c = decompose(box, box.lnP, error, degree, continuation=continuation)
    c['replicas'] = np.array([decompose(box, r, error, degree, C=c['C'], continuation=continuation)['ln_Ceff'] for r in J])
    return box, c


def points(box, c, cuts, number=5):
    """at most five averages over equal intervals of w with covariance; off-diagonal correlations reduced by 10 per cent"""
    with np.errstate(invalid='ignore', divide='ignore'):
        cylinder = 3 / c['inverse_w'] * (np.sqrt(1 / (3 * np.maximum(c['size'], 1e-3))) - 1)      # free energy of a cylinder minus that of the sphere
        s = (np.isfinite(c['ln_Ceff']) & np.isfinite(c['replicas']).all(0) & (c['fraction'] < cuts['bulk']) & (c['separation'] > cuts['separation'])
             & (c['size'] < cuts['size']) & (cylinder > cuts['cylinder']))
    if s.sum() < 4:
        return None
    u, y, J = c['inverse_w'][s], c['ln_Ceff'][s], c['replicas'][:, s]
    w = 1 / u
    number = number if w.max() / w.min() > 1.15 else 2
    number = max(1, len(w) // 2) if len(w) < 2 * number else number
    edges = np.linspace(w.min(), w.max() * (1 + 1e-12), number + 1)
    bins = [g for g in ((w >= a) & (w < b) for a, b in zip(edges, edges[1:])) if g.any()]
    j = np.array([J[:, g].mean(1) for g in bins])
    C = (len(J) - 1) * np.atleast_2d(np.cov(j, bias=True))
    C = 0.9 * C + 0.1 * np.diag(np.diag(C)) + 1e-8 * np.eye(len(bins))
    return dict(box=box.name, beta=float(box.beta), L=int(box.L), small=bool(box.small), w=[float(1 / u[g].mean()) for g in bins], ln_Ceff=[float(y[g].mean()) for g in bins], covariance=C.tolist())


def names():
    return [k[:-2] for k in np.load(DATA / 'droplet_count' / 'distributions.npz').files if k.startswith('box_') and k.endswith('.M')]


def job(a):
    """points of one box for the named variations"""
    name, wanted = a
    low_priority()
    curves, out = {}, {}
    for v in wanted:
        degree, number, large, small = VARIATIONS[v]
        if degree not in curves:
            curves[degree] = analyse(name, degree)
        box, c = curves[degree]
        out[v] = points(box, c, {**SMALL, **small} if box.small else {**LARGE, **large}, number)
    return out


if __name__ == '__main__':
    file = DATA / 'droplet_count' / 'points.json'
    stored = {r['box']: r for r in json.loads(file.read_text())['standard']}
    if '--box' in sys.argv:
        results = [job((sys.argv[sys.argv.index('--box') + 1], ['standard']))]
    else:
        from multiprocessing import Pool
        with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 2) as pool:
            results = list(pool.imap(job, [(n, list(VARIATIONS)) for n in names()]))
        table = {v: [r[v] for r in results if r[v]] for v in VARIATIONS}
        output('droplet_count/points.json').write_text(json.dumps(table) + '\n', newline='\n')
    for r in (r['standard'] for r in results):
        print('%-20s' % r['box'], '  '.join('w = %.1f: C(w) = %.2f(%.0f)' % (w, np.exp(y), 100 * np.exp(y) * np.sqrt(c[i])) for i, (w, y, c) in enumerate(zip(r['w'], r['ln_Ceff'], r['covariance']))))
        print('%20s largest difference of ln C(w) to the stored points: %.1e' % ('', np.abs(np.array(r['ln_Ceff']) - stored[r['box']]['ln_Ceff']).max()))
