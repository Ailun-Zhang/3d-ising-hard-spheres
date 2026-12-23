"""Gas of bubbles in the two-dimensional Ising field theory: from the pressure of independent bubbles to the Yang-Lee edge.

The energy density of the false vacuum has two values, F and F_0, from the two directions of continuation.  Their difference F_0 - F is the pressure of the gas of bubbles.  At a real
energy difference eps it is i times the decay rate.  If the phase of eps grows at fixed |eps|, the bubbles become dense, and at 67.5 degrees the gas is critical: the Yang-Lee edge.

    exact       F_0 - F from the published expansion of the scaling function (scaling_function.py)
    one bubble  z = i Gamma_1 = -(i eps/2 pi) exp(-pi m_q^2/eps)     (the sign belongs to this direction of rotation)
    gas         p(z D^2)/D^2, where p is the pressure of hard disks of diameter 1 at a complex activity (calculations/yang_lee_edge/cluster_series.py)

Two sizes are compared, disks of the radius m/eps of a bubble, D^2 = (2m/eps)^2, and disks that exclude the same area as the mesons,

    D^2 = A/pi = (2m/eps)^2 [1 + 1.2551 l^(2/3) + 0.2129 l^(4/3) - 0.1291 l^2],        l = eps/m^2.

The coefficients are averages over the zeros of the Airy function (mesons.py).  Nothing is adjusted.

    python calculations/bubbles_and_mesons/field_theory/gas_of_bubbles.py            2 s: table, and build/bubbles_and_mesons/gas_of_bubbles.csv for Figure 4
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.field_theory.mesons import TAYLOR, WALL, average, energy_difference, output, pi, wall
from calculations.bubbles_and_mesons.field_theory.scaling_function import M0, XI, free_energy
from calculations.yang_lee_edge.cluster_series import critical_point, pressure

THIRD = average(lambda s: s**3).real * -3 / 175 + TAYLOR[0].real + WALL             # Y(u) = 1 + u + u^2/5 - 3 u^3/175 + ...; first quantum correction at u = 0; mass of a wall
AREA = average(lambda s: s).real, average(lambda s: s**2 / 5).real, THIRD
EDGE = 67.5                                                                         # degrees: pi (Delta - 3/2) with Delta = 15/8


def one_bubble(eps, mass=True):
    """weight of a bubble; mass: with the effect of the field on the mass of a wall"""
    return -1j * eps / (2 * pi) * np.exp(-pi * (wall(eps) if mass else 1) / eps)


def size(eps, mesons=True):
    """D^2 = (excluded area)/pi"""
    return 4 / eps**2 * (1 + AREA[0] * eps ** (2 / 3) + AREA[1] * eps ** (4 / 3) + AREA[2] * eps**2 if mesons else 1)


def exact(angle):
    """F_0 - F at |lambda| = |lambda_edge| and the given phase in degrees"""
    t = np.radians(angle)
    return np.conj(free_energy(XI, pi - t)) - free_energy(XI, pi + t)


def table(angles):
    """angle, and three pressures divided by the weight of a bubble: exact, disks of the size of a bubble, disks with the exclusion of the mesons; last: activity/critical activity"""
    eps = energy_difference(2 * M0 * XI * np.exp(1j * np.radians(np.asarray(angles, float))))
    z, Yc = one_bubble(eps), critical_point(2)[0]
    gas = [np.where(np.abs(z * D2) < abs(Yc), pressure(z * D2, 2) / (z * D2), np.nan) for D2 in (size(eps, False), size(eps))]
    return np.column_stack([angles, exact(angles) / z, *gas, z * size(eps, False) / Yc, z * size(eps) / Yc])


if __name__ == '__main__':
    print('excluded area: A = pi (2m/eps)^2 [1 + %.4f l^(2/3) + %.4f l^(4/3) %+.4f l^2 + ...]' % AREA)
    print('|eps| = %.4f m^2.  Hard disks: Y_c = %.5f, p_c/Y_c = %.4f' % (2 * M0 * XI, critical_point(2)[0], critical_point(2)[1] / critical_point(2)[0]))
    print('\n angle     pressure/weight of one bubble (modulus, phase)                                activity/critical activity')
    print(' of eps     exact              size of a bubble    exclusion by mesons          size of a bubble    exclusion by mesons')
    for row in table([0, 10, 20, 30, 40, 45, 50, 55, 60, 62.5, 65, 66, 67, 67.4]):
        print(' %5.1f     ' % row[0].real + '    '.join('  -             ' if q != q else '%.3f  %+.3f    ' % (abs(q), np.angle(q)) for q in row[1:4]) + '     ' + '           '.join('%.3f %+.3f' % (abs(q), np.angle(q)) for q in row[4:]))
    rows = table(np.concatenate([np.arange(0, 60, 0.5), np.arange(60, 67, 0.1), [67.1, 67.2, 67.3, 67.4, 67.45, 67.499]]))
    with open(output('bubbles_and_mesons/gas_of_bubbles.csv'), 'w', encoding='utf-8', newline='\n') as f:
        f.write('angle of the energy difference,exact pressure/weight of one bubble,hard disks of the size of a bubble,hard disks with the exclusion by mesons\n')
        np.savetxt(f, np.column_stack([rows[:, 0].real, np.abs(rows[:, 1:4])]), '%.6f', delimiter=',', newline='\n')
    i = (rows[:, 0].real < 67) & np.isfinite(rows[:, 3])
    print('\nangles below 67 degrees: largest deviation of the exact pressure from hard disks with the exclusion by mesons %.1f per cent' % (100 * np.abs(rows[i, 1] / rows[i, 3] - 1).max()))
