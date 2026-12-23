"""Scaling function f(z) of the three-dimensional Ising class: this work, the simulation of three lattice models, and earlier parametric forms.

M = h^(1/delta) f(z), z = t h^(-1/Delta), units f(0) = 1 and f -> (-z)^beta for z -> -infinity.  Simulation: data/simulation/table.json (41 points, |z| <= 30).

    python calculations/equation_of_state/comparison.py         5 s; writes build/equation_of_state/scaling_function.csv
"""
import csv
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets import magnetization
from critical_droplets.solver.function import EquationOfState
from critical_droplets.solver.inputs import DATA, barrier, output
from critical_droplets.solver.linear_system import set_precision
from calculations.equation_of_state.ratios_3d import solve, system


class Parametric:
    """M = R^beta theta, t = R (1 - theta^2), H = R^(beta delta) h(theta), h an odd polynomial"""

    def __init__(self, beta, delta, h, source=''):
        self.beta, self.delta, self.gap, self.c = beta, delta, beta * delta, np.array(h, float)
        roots = np.roots(self.c[::-1])
        self.edge = np.sqrt(min(r.real for r in roots if abs(r.imag) < 1e-12 and r.real > 1))      # coexistence, h(edge) = 0
        self.isotherm = self.h(1.)**(-1 / delta)
        self.z0 = (self.edge * (self.edge**2 - 1)**-beta / self.isotherm)**(1 / beta)

    def h(self, theta):
        return theta * np.polyval(self.c[::-1], theta**2)

    def f(self, z):
        z = np.asarray(z, float)
        lo, hi = np.full(z.shape, 1e-14), np.full(z.shape, self.edge * (1 - 1e-15))
        for _ in range(200):
            theta = (lo + hi) / 2
            up = (1 - theta**2) * self.h(theta)**(-1 / self.gap) * self.z0 > z
            lo, hi = np.where(up, theta, lo), np.where(up, hi, theta)
        return theta * self.h(theta)**(-1 / self.delta) / self.isotherm


def simulation():
    rows = json.loads((DATA / 'simulation' / 'table.json').read_text())['table']
    return tuple(np.array([r[k] for r in rows]) for k in ('z', 'f', 'total'))


def earlier_forms():
    d = json.loads((DATA / 'equation_of_state' / 'earlier_forms.json').read_text())
    return {k: Parametric(**v) for k, v in d.items() if k != 'about'}


def calculated(order=22):
    """equation of state from the known exponents and the barrier of a droplet"""
    set_precision(70)
    S = system(order)
    return EquationOfState(S, solve(S, barrier()[0], order))


if __name__ == '__main__':
    z, f, e = simulation()
    columns = {'this work': calculated().f(z), 'closed formula': magnetization(z, 1.)}
    for name, p in earlier_forms().items():
        columns[name] = p.f(z)
    print('largest relative deviation from the simulation (its largest relative error: %.1e)' % (e / f).max())
    for name, v in columns.items():
        d = v / f - 1
        k = np.abs(d).argmax()
        print('   %-24s %.2g per cent at z = %g' % (name, 100 * abs(d[k]), z[k]))
    print('this work: largest deviation in units of the error of the simulation %.1f' % np.abs((columns['this work'] - f) / e)[e > 1e-9].max())
    with open(output('equation_of_state/scaling_function.csv'), 'w', newline='') as out:
        w = csv.writer(out, lineterminator='\n')
        w.writerow(['z', 'simulation', 'error'] + list(columns))
        w.writerows([['%g' % z[i], '%.7f' % f[i], '%.1e' % e[i]] + ['%.7f' % v[i] for v in columns.values()] for i in range(len(z))])
