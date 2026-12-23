"""Zeros of the partition function above T_c: the equation of state at imaginary field against the Ising model in finite boxes.

On the cut h = i y + 0, y > y_c, the magnetization gives the density of zeros, g(y) = Re M(i y + 0)/pi.  In a box of volume V the j-th zero lies where
V Int_(y_c)^(y_j) g dy = N_j, with N_j = 0.484, 1.497, 2.49 for periodic boxes (close to j - 1/2).  The only scales are the cumulants chi2 and chi4 of the
infinite system: Y = y (-chi4/chi2)^(1/2) is universal, and the edge lies at Y_c.  Data: data/equation_of_state/zeros.json, 14 boxes at xi = 3 ... 8.

    python calculations/equation_of_state/zeros.py              5 s
"""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.function import EquationOfState
from critical_droplets.solver.inputs import DATA, barrier
from critical_droplets.solver.linear_system import set_precision
from calculations.equation_of_state.ratios_3d import solve, system

N = (0.484, 1.497, 2.49)


def density(E):
    """universal density of zeros in the variable Y; returns Y_c, the grid of Y and the integral of the density, normalized to chi2 = 1"""
    D, tc = E.Delta, (2 * E.Delta - 1)**-0.5
    x = lambda th: th * (1 - th * th)**-D                                           # h/t^Delta (units c = 1)
    dx = lambda th: (1 - th * th)**(-D - 1) * (1 + (2 * D - 1) * th * th)
    # expansion at zero field: M = C1 h + C4 h^3/6 with m = m1 theta + m3 theta^3
    m1, m3 = (2 / np.pi * (E.r / E.s2).sum()).real, (-2 / np.pi * (E.r / E.s2**2).sum()).real
    scale = np.sqrt(6 * (D - E.beta - m3 / m1))                                     # (-chi4/chi2)^(1/2) in units t = 1
    edge = abs(x(1j * tc))
    Y = edge * scale * (1 + np.linspace(0, 1, 3000)[1:]**2 * 5.0)
    curvature = (dx(1j * tc * (1 + 1e-5)) - dx(1j * tc * (1 - 1e-5))) / (2e-5j * tc)
    s = np.sqrt(2j * (Y[0] / scale - edge) / curvature)
    th, theta = 1j * tc + (s if s.real > 0 else -s), []
    for y in Y / scale:                                                             # theta(i y + 0) by continuation from the edge
        for _ in range(50):
            step = (x(th) - 1j * y) / dx(th)
            th -= step
            if abs(step) < 1e-14:
                break
        theta.append(th)
    theta = np.array(theta)
    g = ((1 - theta**2)**-E.beta * E.m(theta)).real * scale / m1 / np.pi
    count = 0.5 * g[0] * (Y[0] - edge * scale) + np.concatenate([[0], np.cumsum(0.5 * (g[1:] + g[:-1]) * np.diff(Y))])
    return edge * scale, Y, count


if __name__ == '__main__':
    set_precision(70)
    S = system()
    Yc, Y, count = density(EquationOfState(S, solve(S, barrier()[0])))
    data = json.loads((DATA / 'equation_of_state' / 'zeros.json').read_text())
    print('position of the edge: y_c (-chi4/chi2)^(1/2) = %.4f;   from the zeros alone %.2f(%.0f)' % (Yc, data['extrapolated_edge']['value'], 100 * data['extrapolated_edge']['error']))
    print(' xi    L    measured/predicted - 1 in per cent for the first three zeros')
    pulls = {j: [] for j in range(3)}
    for b in data['boxes']:
        scale, kappa, text = np.sqrt(-b['chi4'] / b['chi2']), -b['chi4'] / (b['chi2']**2 * b['V']), ''
        for j, (y, e) in enumerate(zip(b['zeros'], b['errors'])):
            if y is not None:
                predicted = np.interp(N[j] * kappa, count, Y) / scale
                pulls[j].append((y / predicted - 1, np.hypot(e / predicted, 0.002)))
                text += '   %+5.1f(%.1f)' % (100 * pulls[j][-1][0], 100 * e / predicted)
        print('%4.1f  %2d %s' % (b['xi'], b['L'], text))
    for j, v in pulls.items():
        d, w = np.array(v)[:, 0], np.array(v)[:, 1]**-2.
        print('zero %d: weighted mean %+.2f(%.2f) per cent' % (j + 1, 100 * (w * d).sum() / w.sum(), 100 * w.sum()**-.5))
