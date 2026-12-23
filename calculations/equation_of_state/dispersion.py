"""From the decay of the metastable state to the magnetization, in three dimensions.

Below T_c the magnetization is M = |t|^beta f(x), x = h/|t|^Delta.  In a reversed field f is complex, and its imaginary part D(x) is the decay.  If f has no other singularity,

    f(x) = B + (x/pi) int_0^infinity D(x') dx'/[x'(x' + x)],        B = finite part of -(1/pi) int_0^infinity D(x') dx'/x',

so that the decay contains the whole function and the spontaneous magnetization B.  Both relations are tested with the closed formula (critical_droplets/equation_of_state.py), which has no singularity up to the
Yang-Lee edge behind the metastable direction.

The closed formula and its continuation are explicit functions of e = theta^2 - 1, with x = (1 + e)^(1/2) e^(-Delta) for t = -1 (c = 1).

    python calculations/equation_of_state/dispersion.py          1 s
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.equation_of_state import BETA, GAP, amplitudes, m


def f(ln_x, turn=0.):
    """f at x e^(i turn), followed from positive x"""
    ln_x = np.atleast_1d(np.asarray(ln_x, float))
    ln_e = np.where(ln_x > 0, -ln_x / GAP, -ln_x / (GAP - 0.5)) + 0j
    for angle in np.linspace(0, turn, 1 + int(np.ceil(abs(turn) / 0.05))):
        for _ in range(100 if angle == 0 else 8):
            e = np.exp(ln_e)
            step = (np.log1p(e) / 2 - GAP * ln_e - ln_x - 1j * angle) / (e / (1 + e) / 2 - GAP)
            ln_e = ln_e - step
            if abs(step).max() < 1e-14:
                break
    return np.exp(-BETA * ln_e) * m(np.sqrt(1 + np.exp(ln_e)))


if __name__ == '__main__':
    B = amplitudes()[0]
    x, w = np.polynomial.legendre.leggauss(16)
    left = np.arange(-14., 34., 0.5)
    ln_x, weight = (left[:, None] + (x + 1) / 4).ravel(), np.tile(w / 4, len(left))
    D = f(ln_x, np.pi).imag
    print('spontaneous magnetization B = %.9f' % B)
    print('     x         f(x)            from the decay     relative difference')
    worst = 0
    for y in (0.05, 0.3, 1., 5., 20.):
        exact, rebuilt = f(np.log(y))[0].real, B + y / np.pi * np.sum(weight * D / (np.exp(ln_x) + y))
        worst = max(worst, abs(rebuilt / exact - 1))
        print('  %6.2f    %.9f     %.9f        %.0e' % (y, exact, rebuilt, abs(rebuilt / exact - 1)))
    print('largest relative difference %.0e' % worst)
    # at large x:  D = sum_k d_k x^p_k,  p_k = (beta - k)/Delta;  finite part = integral up to X minus the terms at X
    p, X = (BETA - np.arange(9)) / GAP, 16.
    k = (ln_x > 5) & (ln_x < X)
    d = np.linalg.lstsq(np.exp(np.outer(ln_x[k], p - p[0])), D[k] * np.exp(-p[0] * ln_x[k]), rcond=None)[0]
    finite = -(np.sum((weight * D)[ln_x < X]) - np.sum(d * np.exp(p * X) / p)) / np.pi
    print('finite part of -(1/pi) int D dx/x = %.9f, relative difference to B %.0e' % (finite, abs(finite / B - 1)))
