"""The cubic oscillator H = -d^2/du^2 + i (u^3 + lambda u): Yang-Lee edge, points at which excited levels meet, and zeros of the partition function.

The metastable state of a cubic potential is found at lambda = |lambda| e^(4 pi i/5).  Its energy is that of the lowest level E_0(lambda), which is analytic outside the cut lambda < lambda_0.
The edge lambda_0 is the largest real number at which E_0 meets the next level.  The coupling b of the oscillator -d^2/dx^2 + x^2 + i b^(1/2) x^3 is given by lambda = b^(-4/5)/3.

The eigenvalues follow from a basis of oscillator functions on the line Im u = -kappa, where the potential grows in all directions.  At a point where two levels meet (E_i - E_j)^2 is analytic in lambda and has
a simple zero, which is found with secant steps.  All zeros of Z_T = Tr exp(-T H) are negative numbers lambda.  For short lengths T they are 3^(1/3) T^(-2/3) times the zeros of the Airy function.

    python calculations/false_vacuum/cubic_oscillator.py          30 s; writes build/false_vacuum/zeros.json and compares it with data/false_vacuum/zeros.json
"""
import json
import os
import sys
from pathlib import Path

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import scipy.linalg as sl
from scipy.optimize import minimize_scalar
from scipy.special import ai_zeros

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.inputs import DATA, output

MEETING = (-4.0 + 1.1j, -5.3 + 2.1j, -6.6 + 1.0j, -6.5 + 3.0j, -7.8 + 1.9j, -7.6 + 3.9j)                                                               # rough positions
LENGTHS = np.geomspace(0.35, 12, 60)


def levels(lam, size=150):
    """eigenvalues, ordered by their real parts"""
    r, n = max(abs(lam), 1.), size + 4
    kappa, scale, k = 0.75 * np.sqrt(r / 3) + 0.35, 0.62 / r**0.06, np.arange(n)
    x = np.diag(np.sqrt(k[1:] / 2), 1)
    x = x + x.T
    p2 = np.diag(k + 0.5) - (np.diag(np.sqrt(k[1:-1] * k[2:]), 2) + np.diag(np.sqrt(k[1:-1] * k[2:]), -2)) / 2
    u = scale * x - 1j * kappa * np.eye(n)
    E = sl.eigvals((p2 / scale**2 + 1j * (u @ u @ u + lam * u))[:size, :size], check_finite=False)
    return E[np.argsort(E.real)]


def meeting(start, size=150):
    """lambda and E where two levels close to each other at `start` meet"""
    def gap(lam, E=None):
        e = levels(lam, size)[:12]
        if E is None:
            d = np.abs(e[:, None] - e) + 1e9 * np.eye(len(e))
            i, j = np.unravel_index(d.argmin(), d.shape)
        else:
            i, j = np.argsort(abs(e - E))[:2]
        return (e[i] - e[j])**2, (e[i] + e[j]) / 2
    a, b = start, start + 0.01
    (fa, E), (fb, _) = gap(a), gap(b)
    for _ in range(40):
        step = -fb * (b - a) / (fb - fa)
        a, fa, b = b, fb, b + step * min(1, 0.3 / abs(step))
        fb, E = gap(b, E)
        if abs(b - a) < 1e-9 or fb == fa:
            break
    return b, E


def zeros():
    """zeros of the partition function between lambda = -10.4 and -1.5 for 60 lengths"""
    grid, out = np.linspace(-10.4, -1.5, 1200), {}
    spectra = [levels(x) for x in grid]
    for T in LENGTHS:
        Z = []
        for E in spectra:
            E = E[(E.real < 45 / T + 25) & (E.real > -60)]
            Z.append(np.exp(-T * (E - E.real.min())).sum().real)                    # without a positive factor
        Z = np.array(Z)
        i = np.flatnonzero(Z[:-1] * Z[1:] < 0)
        out['%.5f' % T] = [float(x) for x in (grid[i] - Z[i] * (grid[i + 1] - grid[i]) / (Z[i + 1] - Z[i]))[::-1]]
    return out


if __name__ == '__main__':
    print('E_0(0) = %.10f   (known: 1.1562670720)' % levels(0.)[0].real)
    edge = meeting(-2.6)[0].real
    print('Yang-Lee edge lambda_0 = %.7f,  |b| = %.4f' % (edge, (3 * abs(edge))**-1.25))
    print('points at which two excited levels meet, and their complex conjugates:')
    for start in MEETING:
        lam, E = meeting(start)
        print('   lambda = %.6f %+.6f i     E = %.4f %+.4f i' % (lam.real, lam.imag, E.real, E.imag))
    new = zeros()
    output('false_vacuum/zeros.json').write_text(json.dumps(new, indent=0) + '\n', encoding='utf-8', newline='\n')
    first, last = new['%.5f' % LENGTHS[0]][0], new['%.5f' % LENGTHS[-1]][0]
    print('zeros of the partition function: largest one %.4f for T = %.2f (Airy function: %.4f), %.4f for T = %.0f (edge: %.4f)' % (first, LENGTHS[0], 3**(1 / 3) * LENGTHS[0]**(-2 / 3) * ai_zeros(1)[0][0], last, LENGTHS[-1], edge))
    stored = json.loads((DATA / 'false_vacuum' / 'zeros.json').read_text(encoding='utf-8')) if (DATA / 'false_vacuum' / 'zeros.json').exists() else new
    print('largest difference to the stored zeros %.0e' % max(np.abs(np.array(new[k]) - v).max() for k, v in stored.items()))
    # two dimensions: end of the line on which both stationary points have equal weight, sin(x) = 9 |b| (x + pi)/(2 pi), and the largest value of the logarithm of the normal ordering
    top = -minimize_scalar(lambda x: -np.sin(x) / (x + np.pi), bounds=(0.5, 2), method='bounded', options=dict(xatol=1e-10)).fun
    print('two dimensions: largest |b| on the line of equal weight %.4f;  largest value of l(|b|) %.4f, at |b| = 2 pi/9' % (2 * np.pi / 9 * top, -3 / (8 * np.pi) * (1 + np.log(2 * np.pi / 9))))
