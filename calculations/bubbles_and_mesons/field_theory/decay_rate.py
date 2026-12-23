"""Decay rate of the false vacuum in the two-dimensional Ising field theory, against the rate of single bubbles.

Single bubbles appear at the rate Gamma_1 = (eps/2 pi) exp(-pi m_q^2/eps) per area, where eps is the energy difference of the two vacua and m_q^2 = m^2 (1 + 0.0710 eps^2/m^4) the mass
of a wall between them.  The exact rate Gamma and the exact eps come from two calculations:

    the published expansion of the scaling function (scaling_function.py), for lambda >= 0.6; at smaller fields the rate is too small for its accuracy of 3e-7;
    the theory on a circle whose axis is turned by 30 or 40 degrees in the complex plane.  There the false vacuum is an isolated level, and twice its imaginary part is the rate.

lambda = 2 M_0 h/m^2 is the energy difference to leading order in the field h.  Pairs of bubbles do not change the rate to first order, because their contribution is real while the
rate is an imaginary part.  This is why the ratio stays close to one although the barrier pi m^2/eps falls to three.

    python calculations/bubbles_and_mesons/field_theory/decay_rate.py              1 s: table of Gamma/Gamma_1
    python calculations/bubbles_and_mesons/field_theory/decay_rate.py --run        4 min: the levels on a circle again, compared with data/bubbles_and_mesons/two_vacua.csv
    python calculations/bubbles_and_mesons/field_theory/decay_rate.py --run 0.7    10 s: only at lambda = 0.7
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.field_theory.mesons import DATA, low_priority, output, pi, wall
from calculations.bubbles_and_mesons.field_theory.scaling_function import M0, SMALL_FIELD, vacua

STORED = DATA / 'bubbles_and_mesons' / 'two_vacua.csv'


def single_bubbles(eps):
    return eps / (2 * pi) * np.exp(-pi * wall(eps) / eps)


def on_circle(lam, angle, circumference, highest=18):
    """energy difference, rate, and truncation errors, from the levels of both vacua on a circle, extrapolated in the truncation level"""
    from calculations.yang_lee_edge.field_theory_2d import eigenstates as S
    from calculations.bubbles_and_mesons.field_theory.circle_levels import extrapolated
    xi, frame, found = lam / (2 * M0), S.Frame(angle, circumference, 10), []
    full, levels = S.model(highest, 1).set(frame.m, circumference), list(range(4, highest + 1))
    for turn, x in ((0.0, xi), (-180.0, -xi)):
        _, _, _, U = frame.nearest(xi, turn, sum(g * x**n for n, g in enumerate(SMALL_FIELD[:4], 1)))
        E, error = extrapolated(levels, S.nested(full, frame.h(xi, turn), U[:, 0], 10, levels, L0=9, tol=1e-13)[0])
        found.append((frame.inv(E, 0)[0], error / circumference))
    (true, e), (false, f) = found
    return (false - true).real, 2 * abs(false.imag), e + f, 2 * f


def stored():
    """lambda, energy difference, rate, and Gamma/Gamma_1 with its error, from two of the three calculations"""
    table, out = np.loadtxt(STORED, delimiter=',', skiprows=1), []
    for lam in np.unique(table[:, 0]):
        rows = table[table[:, 0] == lam][[0, 2] if lam < 0.5 else [0, 1]]           # at weak field the larger circumference, at strong field the other angle
        weight = 1 / np.maximum(rows[:, 6] / rows[:, 4], 5e-5) ** 2
        eps, rate = (weight @ rows[:, k] / weight.sum() for k in (3, 4))
        ratio = rows[:, 4] / single_bubbles(rows[:, 3])
        out.append((lam, eps, rate, rate / single_bubbles(eps), max((rows[:, 6] / rows[:, 4]).min(), abs(ratio[0] - ratio[1]) / 2)))
    return np.array(out)


if __name__ == '__main__':
    if '--run' in sys.argv:
        low_priority()
        chosen, table, worst = [float(x) for x in sys.argv[sys.argv.index('--run') + 1:]], np.loadtxt(STORED, delimiter=',', skiprows=1), [0, 0]
        with open(output('bubbles_and_mesons/two_vacua.csv'), 'w', encoding='utf-8', newline='\n') as f:
            f.write('lambda,angle of the axis,circumference,energy difference,rate,error of the energy difference,error of the rate\n')
            for lam, angle, circumference, eps, rate, *_ in table:
                if not chosen or lam in chosen:
                    new = on_circle(lam, angle, circumference)
                    worst = [max(worst[0], abs(new[0] - eps)), max(worst[1], abs(new[1] / rate - 1))]
                    f.write('%g,%g,%g,%.9f,%.10e,%.1e,%.1e\n' % (lam, angle, circumference, *new))
        print('both vacua on a circle again: largest difference of eps %.1e, largest relative difference of the rate %.1e\n' % tuple(worst))
    print('            barrier   energy difference          Gamma/Gamma_1')
    print('lambda     pi/eps    function     circle        function    circle')
    circle = stored()
    for lam, eps, _, ratio, error in circle[circle[:, 0] > 0.35]:
        e, rate = vacua(lam)
        a, b = ('%.6f' % e, '%.5f' % (rate / single_bubbles(e))) if lam > 0.59 else ('   -    ', '   -   ')
        print(' %.2f      %5.2f     %s     %.6f      %s     %.5f(%d)' % (lam, pi / eps, a, eps, b, ratio, max(1, round(1e5 * error))))
    lam = np.arange(0.6, 1.0051, 0.005)
    e, rate = vacua(lam)
    deviation = rate / single_bubbles(e) - 1
    print('\nlargest deviation from single bubbles for 0.6 < eps < 1: %.2f per cent, at eps = %.2f' % (100 * np.abs(deviation).max(), e[np.abs(deviation).argmax()]))
    e, rate = vacua(np.array([0.6, 0.7, 0.8, 0.9, 1.2]))
    print('Gamma/Gamma_1 without the effect of the field on the mass of a wall, at lambda = 0.6, 0.7, 0.8, 0.9, 1.2: ' + ', '.join('%.3f' % v for v in rate / (e / (2 * pi) * np.exp(-pi / e))))
