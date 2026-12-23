"""Two dimensions: the gas of critical droplets has its critical points at the Yang-Lee edge and at the further critical points of the Ising field theory.

The droplets of the metastable phase have the exactly known weight, Y = (2i/pi^2) w e^(-w) f(pi/w), with w the barrier.  The function f contains
the fluctuations of the walls at the contact of two droplets (critical_droplets/solver/gas.py).  The equation Y = Y_c of hard disks has the solutions
w_n, arg Y = -(2n-1) pi.  The first one is the Yang-Lee edge; its direction gives the gap exponent, Delta = 3/2 + arg(w_1)/pi.  The points
n = 1 ... 6 are compared with the critical points found in the field theory at complex couplings (field_theory_2d/critical_points.py).

    python calculations/yang_lee_edge/two_dimensions.py          2 s
"""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.gas import Gas2D
from critical_droplets.solver.inputs import DATA

SBAR = 1.357838341706595                                                           # spontaneous magnetization of the field theory, B = SBAR m^(1/8)
NEXT_ORDER = 0.4                                                                   # natural size of the unknown term (pi/w)^2 in ln Y


def field_theory():
    """n -> (w_n, error) with w = pi/(2 SBAR xi), rotated to the convention arg w > 0 of the gas"""
    table, out = json.loads((DATA / 'field_theory_2d' / 'positions.json').read_text()), {}
    for n in range(1, 7):
        r, angle, dr, da = table[str(n)]
        out[n] = np.pi / (2 * SBAR * r) * np.exp(1j * np.radians(angle - 180)), np.hypot(dr / r, np.radians(da))
    return out


def gap_exponent():
    """Delta from the first critical point and its error, the shift by a term of the next order"""
    class Shifted(Gas2D):
        c = 0

        def ln_weight(self, w):
            import mpmath as mp
            return super().ln_weight(w) + self.c * (mp.pi / w)**2
    values = []
    for c in (0, NEXT_ORDER, -NEXT_ORDER):
        gas = Shifted()
        gas.c = c
        values.append(float(gas.critical_point()[0]))
    return values[0], max(abs(values[1] - values[0]), abs(values[2] - values[0]))


def points():
    """n -> (w of the field theory, relative error, w of hard disks, w with fluctuating walls)"""
    return {n: (w, e, complex(Gas2D(walls=False).critical_point(n)[1]), complex(Gas2D().critical_point(n)[1])) for n, (w, e) in field_theory().items()}


if __name__ == '__main__':
    D, dD = gap_exponent()
    print('gap exponent from the first critical point: Delta = %.4f(%.0f)   exact 1.875;   hard disks without fluctuations of the walls: %.4f' % (D, dD * 1e4, float(Gas2D(walls=False).critical_point()[0])))
    print(' n    field theory w (relative error)      hard disks             fluctuating walls      |w_gas/w - 1| in per cent')
    worst = 0
    for n, (w, e, hard, walls) in points().items():
        q = 100 * abs(walls / w - 1)
        worst = max(worst, q)
        print(' %d   %7.4f %+8.4f i  (%.4f)      %7.4f %+8.4f i    %7.4f %+8.4f i     %.2f   (hard disks %.2f)' % (n, w.real, w.imag, e, hard.real, hard.imag, walls.real, walls.imag, q, 100 * abs(hard / w - 1)))
    print('largest difference %.2f per cent' % worst)
