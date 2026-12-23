"""Does the Yang-Lee edge stay on the ray h ~ i t^Delta when t is turned from t > 0 to t < 0?  Test with finite systems.

The position of the edge on the fuzzy sphere with N electrons is described by

    h e^(...)/(i t^Delta) = A (1 + c1 U^2 + c2 U^2.785 + c3 U^4),      U = (t N^(1/2nu))^(-nu),

with scaling fields t -> t exp(b u + b2 u^2), h -> h exp(a u + a2 u^2), u = ln(h_x/h_c).  U^2 is the curvature of the sphere, 2.785 = 3 - 0.215 follows from the dimension of
the field at the edge.  All constants are real and are fitted to real t > 0 only.  Sixteen forms of the law in six windows; those with a residual below 10^-4 are kept.
The law is then continued to t = |t| e^(i chi) and compared with the measured positions: ratio 1 means that the edge stays on the ray.

In two dimensions (Ising chain) the amplitude is known and the law has two corrections and the lattice terms (a0 + a1 x^2)/L^2.

    python calculations/complex_temperature/finite_size_law.py          5 s; writes build/complex_temperature/ratio.csv
"""
import csv
import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.inputs import DATA, output

DELTA, NU, H_C = 1.563494, 0.629971, 3.16
NAMES = ('A', 'c1', 'c2', 'c3', 'a', 'b', 'a2', 'b2', 'e')                          # e: additional correction 1 + e N^(-0.415)
FORMS = ('A c1 a', 'A c1 a b', 'A c1 c2 a b', 'A c1 c3 a b', 'A c1 c2 c3 a b', 'A c1 a b a2 b2', 'A c1 c3 a b a2', 'A c1 c3 a b b2', 'A c1 c2 a b a2', 'A c1 c2 a b b2', 'A c1 c2 a b a2 b2',
         'A c1 c3 a b a2 b2', 'A c1 c2 c3 a b a2 b2', 'A c1 c2 a b a2 b2 e', 'A c1 c3 a b a2 b2 e', 'A c1 c2 c3 a b a2 b2 e')
WINDOWS = ((12, 40, 11), (12, 40, 10), (14, 40, 11), (12, 34, 11), (10, 40, 11), (12, 40, 12))      # range of |t| N^(1/2nu), smallest N
SPHERE = json.loads((DATA / 'complex_temperature' / 'fuzzy_sphere.json').read_text())
CHAIN = json.loads((DATA / 'complex_temperature' / 'ising_chain.json').read_text())


def angle(t):
    a = np.angle(t)
    return np.where(a < -1e-9, a + 2 * np.pi, a)


def power(t):
    return np.exp(DELTA * (np.log(np.abs(t)) + 1j * angle(t)))


def law(p, N, t, hc=H_C):
    """h/(i t^Delta)"""
    A, c1, c2, c3, a, b, a2, b2, e = p
    u = np.log(1 + t / hc)
    s = t * np.exp(b * u + b2 * u * u)
    U = np.exp(-NU * (np.log(np.abs(s)) + 1j * angle(s) + np.log(N) / (2 * NU)))
    return A * (1 + c1 * U**2 + c2 * U**2.785 + c3 * U**4) * np.exp(DELTA * (b * u + b2 * u * u) - (a * u + a2 * u * u)) * (1 + e * N**-0.415)


def fits(shift=0.):
    """parameters of all fits with a residual below 1e-4; shift of the critical field"""
    out = []
    for form in FORMS:
        index = [NAMES.index(n) for n in form.split()]
        for low, high, smallest in WINDOWS:
            d = [r for r in SPHERE['real'] if low <= r['s'] <= high and r['N'] >= smallest]
            N, t = np.array([r['N'] for r in d], float), np.array([r['t'] for r in d]) - shift + 0j
            q, p = np.array([r['h'] for r in d]) / power(t).real, np.array([.28, 16., 0, 0, 0, 0, 0, 0, 0])

            def full(x):
                v = p.copy()
                v[index] = x
                return v
            s = least_squares(lambda x: (law(full(x), N, t, H_C + shift) / q - 1).real, p[index], x_scale=np.maximum(np.abs(p[index]), .1), max_nfev=2000)
            if np.sqrt(np.sum(s.fun**2) / (len(d) - len(index))) <= 1e-4:
                out.append(full(s.x))
    return out


def ratios(p, N, s, shift=0.):
    """chi -> measured position/law"""
    r = next(q for q in SPHERE['rotated'] if (q['N'], q['s']) == (N, s))
    t, h = (np.array([complex(*v) for v in r[k]]) for k in ('t', 'h'))
    return np.array(r['chi']), h / (1j * power(t - shift)) / law(p, float(N), t - shift, H_C + shift)


def spread(shift=0.):
    """chi, modulus (median, min, max), phase in degrees (median, min, max) over the fits and s = 20, 24, 28 for N = 15"""
    kept = fits(shift)
    chi = ratios(kept[0], 15, 20)[0]
    v = np.array([ratios(p, 15, s, shift)[1] for p in kept for s in (20, 24, 28)])
    m, f = np.abs(v), np.degrees(np.angle(v))
    return len(kept), kept, chi, *(np.stack([np.median(x, 0), x.min(0), x.max(0)]) for x in (m, f))


def chain_law(p, x, L, chi, second=4.4):
    z = x * np.exp(1j * chi)
    return (1 + p[0] * np.exp(-2.4 * np.log(z)) + p[1] * np.exp(-second * np.log(z))) * np.exp((p[2] + p[3] * z * z) / L**2)


def chain_fit():
    d = [r for r in CHAIN if 5 <= r['x'] <= 10]
    L, x, q = np.array([r['L'] for r in d], float), np.array([r['x'] for r in d]), np.array([r['q'][0][0] for r in d])
    return least_squares(lambda p: (chain_law(p, x, L, 0.) / q - 1).real, [6., 0., 0., 0.]).x


def chain_ratios(p, L, x):
    r = next(q for q in CHAIN if (q['L'], q['x']) == (L, x))
    chi = np.array(r['chi'])
    return chi, np.array([complex(*v) for v in r['q']]) / chain_law(p, x, L, np.radians(chi))


if __name__ == '__main__':
    n, kept, chi, m, f = spread()
    print('fuzzy sphere, N = 15, |t| N^(1/2nu) = 20 ... 28: position of the edge divided by the law fitted at real t > 0 (%d of %d fits kept)' % (n, len(FORMS) * len(WINDOWS)))
    print('   arg t    modulus: median (range)       phase: median (range), degrees')
    for c in (60, 100, 120, 140, 150, 160, 170, 180):
        k = int(np.argmin(np.abs(chi - c)))
        print('   %3d      %.3f (%.3f, %.3f)          %+.1f (%+.1f, %+.1f)' % (c, *m[:, k], *f[:, k]))
    p = chain_fit()
    print('Ising chain, L = 16, |t| L = 9:  ' + ',  '.join('%d: %.3f, %+.1f' % (c, abs(v), np.degrees(np.angle(v))) for c, v in zip(*chain_ratios(p, 16, 9.)) if c in (60, 100, 120, 130, 140, 150)))
    scan = [spread(shift) for shift in (-.02, -.01, .01, .02)] + [(n, kept, chi, m, f)]
    print('critical field varied between 3.14 and 3.18 (range over all fits):  ' + ',  '.join('%d: modulus %.2f ... %.2f, phase %+.0f ... %+.0f' % (
        c, min(s[3][1, k] for s in scan), max(s[3][2, k] for s in scan), min(s[4][1, k] for s in scan), max(s[4][2, k] for s in scan)) for c in (140, 160) for k in [int(np.argmin(np.abs(chi - c)))]))
    with open(output('complex_temperature/ratio.csv'), 'w', newline='') as out:
        w = csv.writer(out, lineterminator='\n')
        w.writerow(('chi', 'modulus', 'phase', 'modulus_min', 'modulus_max', 'phase_min', 'phase_max'))
        for k, c in enumerate(chi):
            w.writerow(['%g' % c] + ['%.4f' % v for v in (m[0, k], f[0, k], min(s[3][1, k] for s in scan), max(s[3][2, k] for s in scan), min(s[4][1, k] for s in scan), max(s[4][2, k] for s in scan))])
