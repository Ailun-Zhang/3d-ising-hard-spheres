"""Mesons in the true vacuum of the Ising chain, and the energy difference of the two vacua.

1.  Energy difference.  For h > 0 the energy per site of the true vacuum is an analytic function e(h).  The energy of the false vacuum is its continuation to -h, up to the decay.  With
    e(h) = e_0 - M_0 h + c_2 h^2 + c_3 h^3 + ... the difference of the two is eps = 2 M_0 h - 2 c_3 h^3 - 2 c_5 h^5 - ...  This series is asymptotic.  Its first terms leave an
    uncertainty of the order of the decay rate.
2.  Energies of the mesons.  The field is switched on along the magnetization, and the magnetization oscillates with the frequencies E_n.  They are extracted from a record of 1000
    values, every 0.25 units of time, with the method ESPRIT (R. Roy and T. Kailath, IEEE Trans. ASSP 37, 984 (1989)).

    python calculations/bubbles_and_mesons/spin_chain/true_vacuum.py               10 s: energy difference; frequencies in the stored record
    python calculations/bubbles_and_mesons/spin_chain/true_vacuum.py --run         1 min: the record again, compared with data/bubbles_and_mesons/true_vacuum.csv
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.spin_chain.chain import UP, State, magnetization, mesons, omega, vacuum
from critical_droplets.solver.inputs import DATA, NUMBERS, low_priority, output

CHAIN, STEP, TIME = NUMBERS['spin_chain'], 0.25, 250


def energy_difference(g, h, largest, orders=(6, 7, 8)):
    """partial sums of the series after h^3 and h^5, for several degrees of the fit; `largest`: largest field used"""
    fields = largest * np.array([0.15, 0.22, 0.3, 0.38, 0.46, 0.54, 0.62, 0.7, 0.78, 0.86, 0.93, 1.0])
    state, e = State(40, 1e-15, UP), []
    for x in fields:
        e.append(state.project(g, x, (100, 200, 300, 500, 40)).energy(g, x))
    k = (np.arange(400000) + 0.5) * np.pi / 400000
    rest, sums = np.array(e) + omega(k, g).mean() / 2 + magnetization(g) * fields, []          # e(h) - e_0 + M_0 h, both known exactly
    for degree in orders:
        n, weight = np.arange(2, degree + 1), 1 / fields**2
        c = np.linalg.lstsq((fields[:, None] / largest) ** n * weight[:, None], rest * weight, rcond=None)[0] / largest**n
        third = 2 * magnetization(g) * h - 2 * c[1] * h**3
        sums.append((third, third - 2 * c[3] * h**5))
    return np.array(sums)


def record(g, h, time=TIME):
    """magnetization after the field has been switched on along it"""
    state, values = vacuum(g), []
    state.bond, state.cut, state.lost = 120, 1e-10, 0.0
    values.append(-state.order_parameter())
    state.evolve(lambda t: g, lambda t: -h, time, 0.05, lambda s, t: values.append(-s.order_parameter()), every=5)
    return np.array(values)


def frequencies(x, number=30):
    """frequencies and amplitudes of the strongest oscillations above the threshold of a single wall pair"""
    x = x - x.mean()
    n, half = len(x), len(x) // 2
    U = np.linalg.svd(np.array([x[i:i + half] for i in range(n - half + 1)]).T, full_matrices=False)[0][:, :number]
    z = np.linalg.eigvals(np.linalg.lstsq(U[:-1], U[1:], rcond=None)[0])
    a = np.linalg.lstsq(z[None, :] ** np.arange(n)[:, None], x.astype(complex), rcond=None)[0]
    w, a = np.angle(z) / STEP, 2 * np.abs(a)
    keep = (w > 0.05) & (a > 1e-4)
    order = np.argsort(w[keep])
    return w[keep][order], a[keep][order]


if __name__ == '__main__':
    low_priority()
    g, h = 0.75, 0.06
    eps, error = CHAIN['energy_difference']['%g, %g' % (g, h)]
    sums = energy_difference(g, h, 0.022)
    print('g = %g, h = %g:  2 M_0 h = %.5f, with the term h^3 %.5f, with h^5 %.5f to %.5f;  used: eps = %.5f(%d)' % (g, h, 2 * magnetization(g) * h, sums[:, 0].mean(), *np.sort(sums[:, 1])[[0, -1]], eps, round(1e5 * error)))
    x = np.loadtxt(DATA / 'bubbles_and_mesons' / 'true_vacuum.csv', delimiter=',', skiprows=1)[:, 1]
    if '--run' in sys.argv:
        new = record(g, h)
        with open(output('bubbles_and_mesons/true_vacuum.csv'), 'w', encoding='utf-8', newline='\n') as f:
            f.write('time,magnetization\n')
            np.savetxt(f, np.column_stack([STEP * np.arange(len(new)), new]), '%.2f,%.10f', newline='\n')
        print('largest difference to the stored record %.1e' % np.max(np.abs(new - x)))
        x = new
    w, a = frequencies(x)
    start = np.argmax(a)                                                            # the lightest meson is the strongest oscillation; lower lines are differences of two energies
    print('energies of the mesons, frequencies of the magnetization: ' + '  '.join('%.4f' % y for y in w[start:start + 8]))
    print('two walls, matrix elements of the field to first order  : ' + '  '.join('%.4f' % y for y in mesons(g, h, eps, number=8)))
    print('E_n/eps                                                 : ' + '  '.join('%.3f' % (y / eps) for y in w[start:start + 5]))
