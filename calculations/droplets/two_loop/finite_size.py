"""Weight of a critical droplet of finite size to two loops, for a real and for a complex barrier.

The activity of the critical droplets is Y = i C(w) w^(8/3) e^(-w).  At a fixed tension s = Sigma xi^2 the logarithm of C(w) is a series in 1/s,

    ln C(w) = 4 pi s T_0(x) + T_1(x) - (7/6) ln(4 pi s) + T_2(x)/(4 pi s) + ...,        x = 16 pi s/(3 w),

with one function of x for the energy of the droplet, its Gaussian fluctuations, and two loops.  They follow from the action S(e), the determinant L(e) = ln|det'|, and the graphs X(e)
of a droplet with e^2 = x (weight.py), where e is three times the field.  The field, the magnetization, and the correlation length are renormalized to two loops.  For large w

    ln C(w) = ln C - ln(w)/(3w) + O(1/w).

At the Yang-Lee edge w is complex, and so is the radius of the droplet.  The three functions are real-analytic: one set of real coefficients describes the values at 17 real and
16 complex points x.  The size of the missing orders is estimated by [0.16^2 + (2/w)^2]^(1/2).

    python calculations/droplets/two_loop/finite_size.py                 15 s: ln C(w) for real and complex w; one real point again
    python calculations/droplets/two_loop/finite_size.py --run           15 min: all points again, written to build/two_loop
"""
import json
import os
import sys
import warnings
from pathlib import Path

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')                              # the matrices are small
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.two_loop import graphs
from calculations.droplets.two_loop.waves import Phi4Droplet, Waves
from calculations.droplets.two_loop.weight import C2, DATA, M1, M2, NUMBERS, T1, T2, constant_3d, low_priority, output, pi, stored, two_loop_term

STORED = DATA / 'two_loop' / 'finite_size.jsonl'
S1 = T1 - M1                                                                        # tension times xi^2 to one and two loops
S2 = T2 - M2 - M1 * S1
D1 = 3 * T1 - 2 - S1                                                                # the same for the ratio x
D2 = 3 * T2 + 3 * T1**2 - 6 * T1 + 3 - S2


class Droplet:
    """droplet of radius R, real or complex"""

    def __init__(self, R, panel=None, near=None):
        """a complex droplet is defined by its value f = near at the real part of the radius, which fixes the imaginary part"""
        self.R, self.near = R, near
        if np.iscomplexobj(R):
            self.at = float(np.real(R)) if near is None else near[0]
            self.value = -np.tanh((self.at - R) / 2) + 2 / (3 * R) if near is None else near[1]
            self.bg = Phi4Droplet(self.at, d=3, plen=panel or 1.0, p=18, c0=self.value, Rguess=R)
        else:
            self.bg = Phi4Droplet(float(R), d=3, plen=panel or 1.5)
        self.x = self.bg.eps ** 2

    def moved(self, step, panel=None):
        return Droplet(self.R + step, panel, (self.at, self.value + step / 2) if np.iscomplexobj(self.R) else None)

    def action(self):
        """h = S/(32 pi/9) and its derivative with respect to x, from dS/d(field) = -int (f - f_outside)"""
        bg, g = self.bg, self.bg.g
        volume = 4 * pi * (g.quad(g.r**2 * (bg.f - bg.f_out)) + (g.edges[0] ** 3 / 3 * (bg.f_in - bg.f_out) if g.edges[0] > 0 else 0))
        return bg.S / (32 * pi / 9), -volume / (18 * bg.eta) / (32 * pi / 9)


def with_size(x):
    """the droplet with e^2 = x"""
    R = 2 / np.sqrt(x) * (1 - 0.435 * x)
    start = Droplet(R, 3.0)
    a, b = 0.0, 0.02 * R
    fa, fb = start.x - x, start.moved(b, 3.0).x - x
    for _ in range(14):
        a, fa, b = b, fb, b - fb * (b - a) / (fb - fa)
        fb = start.moved(b, 3.0).x - x
        if abs(fb) < 2e-13:
            break
    return start.moved(b)


def functions(x):
    """T_0, T_1, T_2 at the point x"""
    drop = with_size(x)
    x, step, size = drop.x, 0.01 * drop.R, np.real(drop.R)
    around = {k: drop.moved(k * step) for k in (-2, -1, 1, 2)}
    determinant = lambda d: Waves(d.bg, int(max(300, 50 * size))).lndet(absneg=True)

    def slope(f):
        near, far = ((f(around[k]) - f(around[-k])) / (around[k].x - around[-k].x) for k in (1, 2))
        return (4 * near - far) / 3
    (h, h1), h2, L, L1 = drop.action(), slope(lambda d: d.action()[1]), determinant(drop), slope(determinant)
    fine = dict(n_rho=14, n_rp=12, dr=1.8, out_len=1.0, n_out=10, n_ang=20) if np.iscomplexobj(x) else dict(n_rho=12)
    X = graphs.two_loop(drop.bg, int(max(500, 120 * size)), **fine)['X']
    return (-4 / 3 * (h - 1 / x),
            4 / 3 * (S1 * h - D1 * x * h1) - L / 2 + 1.5 * np.log(4 * h / (6 * pi)) + 3 * np.log(4) - 1.5 * np.log(x) - 8 / 3 * np.log(4 / (3 * x)),
            4 / 3 * (S2 * h + S1 * D1 * x * h1 - D2 * x * h1 - D1**2 * x**2 * h2 / 2) - D1 * x * L1 / 2 - 1.5 * S1 + 1.5 * D1 * x * h1 / h - 1.5 * D1 + 8 * pi / 3 * X + 3 * (T1 - 1))


class Series:
    """an analytic function of x with the known terms `fixed` and real coefficients for the powers x^k and x^2 ln x"""

    def __init__(self, x, y, powers, fixed=lambda x: 0 * x, logarithm=False):
        self.powers, self.fixed, self.logarithm = powers, fixed, logarithm
        M, r = self.terms(x), y - fixed(x)
        self.c = np.linalg.lstsq(np.concatenate([M.real, M.imag]), np.concatenate([r.real, r.imag]), rcond=None)[0]
        self.error = np.abs(M @ self.c - r).max()

    def terms(self, x):
        return np.stack([x**k for k in self.powers] + ([x**2 * np.log(x)] if self.logarithm else []), -1)

    def __call__(self, x):
        x = np.atleast_1d(np.asarray(x, complex))
        return self.fixed(x) + self.terms(x) @ self.c


def fitted(more=0):
    """T_0, T_1, T_2 as functions of x;  more: number of further powers"""
    rows = [json.loads(line) for line in open(STORED, encoding='utf-8')]
    x, T = np.array([complex(*r['x']) for r in rows]), [np.array([complex(*r[k]) for r in rows]) for k in ('T0', 'T1', 'T2')]
    at_zero = 4 * pi * two_loop_term(constant_3d(stored(3))[0])                      # large droplets
    return (Series(x, T[0], range(1, 7 + more), lambda x: -4 / 3 * C2 + 0 * x), Series(x, T[1], range(6 + more)),
            Series(x, T[2], range(1, 5 + more), lambda x: at_zero + 0.25 * x * np.log(x), True))


def ln_C_eff(w, s, series):
    """energy, one loop, two loops"""
    Y = 4 * pi * s
    x = 4 / 3 * Y / np.atleast_1d(np.asarray(w, complex))
    return np.array([Y * series[0](x), series[1](x) - 7 / 6 * np.log(Y), series[2](x) / Y])



def first_correction(series):
    """a, b, c in the coefficient of 1/w at a fixed tension, a s^2 + b s + ln(s)/3 + c, from the slopes of the three functions at x = 0"""
    return 64 * pi**2 / 3 * series[0].c[0], 16 * pi / 3 * series[1].c[1], 4 / 3 * series[2].c[0] + np.log(16 * pi / 3) / 3


if __name__ == '__main__':
    warnings.simplefilter('ignore', RuntimeWarning)
    low_priority()
    rows = [json.loads(line) for line in open(STORED, encoding='utf-8')]
    if '--run' in sys.argv:
        worst = 0
        with open(output('two_loop/finite_size.jsonl'), 'w', encoding='utf-8', newline='\n') as f:
            for r in rows:
                x = complex(*r['x'])
                T = functions(x if x.imag else x.real)
                worst = max(worst, *(abs(a - complex(*r[k])) for a, k in zip(T, ('T0', 'T1', 'T2'))))
                f.write(json.dumps({'x': r['x'], **{k: [float(np.real(a)), float(np.imag(a))] for k, a in zip(('T0', 'T1', 'T2'), T)}}) + '\n')
                print('x = %s calculated again;  largest difference so far to the stored values %.1e' % (np.round(x, 4), worst), flush=True)
    s, series = NUMBERS['barrier']['Sigma_xi2'][0], fitted()
    r = rows[0]
    T = functions(r['x'][0])
    print('one point again, x = %.4f: T_0 = %.5f, T_1 = %.5f, T_2 = %.5f, largest difference to the stored values %.0e' % (r['x'][0], *T, max(abs(a - r[k][0]) for a, k in zip(T, ('T0', 'T1', 'T2')))))
    print('fits with real coefficients to %d points, largest deviations: %.0e, %.0e, %.0e' % (len(rows), *(t.error for t in series)))
    q = np.array([first_correction(fitted(k)) for k in (-1, 0, 1)])                 # error: other numbers of powers
    total = q @ (s * s, s, 1) + np.log(s) / 3
    print('coefficient of 1/w: %.1f(%.0f) s^2 %+.1f(%.0f) s + ln(s)/3 %+.2f(%.0f) = %.1f(%.0f)' % (*(v for k in range(3) for v in (q[:, k].mean(), (10, 10, 100)[k] * np.ptp(q[:, k]) / 2)), total.mean(), 10 * np.ptp(total) / 2 + 0.5))
    print('\ns = %.4f     energy     one loop   two loops   ln C(w)    error   C(w)' % s)
    for w in (10, 13, 16, 20, 25, 40, 100):
        a, b, c = ln_C_eff(w, s, series)[:, 0].real
        print('w = %-4d     %.3f      %+.3f     %+.3f      %.3f      %.2f    %.1f' % (w, a, b, c, a + b + c, np.hypot(0.16, 2 / w), np.exp(a + b + c)))
    mean = lambda s, phase=0.0: ln_C_eff(np.linspace(13, 20, 29) * np.exp(1j * phase), s, series).sum(0).mean()
    print('mean of ln C(w) for 13 < |w| < 20:  %.3f (C(w) = %.1f);  at the phases 0.2, 0.3, 0.4 of w: %s' % (mean(s).real, np.exp(mean(s).real), ',  '.join('%.3f %+.3f i' % (z.real, z.imag) for z in (mean(s, p) for p in (0.2, 0.3, 0.4)))))
