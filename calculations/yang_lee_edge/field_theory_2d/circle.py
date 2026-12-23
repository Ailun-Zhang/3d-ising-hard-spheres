"""Weight and contact distance of critical droplets, measured in the two-dimensional Ising field theory at the Yang-Lee edge.

On a circle of circumference L < sqrt(3) d_c every droplet meets only the next one along the axis of the cylinder.  The gas of disks is then one-dimensional and solvable: with
the weight z of a droplet per area, its pressure p per length of the axis obeys

    p = z I(p),      I(p) = int_{-L/2}^{L/2} ds <exp[-p (d_c^2 - s^2)^(1/2)]>.

Its solutions p_j are levels of the field theory on the circle, E_j = E_0 - p_j, where E_0 belongs to the short route, without droplets.  Two levels give d_c, because z drops out of
p_0/I(p_0) = p_1/I(p_1), and then z.  The mean <...> contains the variance v3 lambda^(4/3) (2R)^2 of the contact distance (calculations/droplets/walls_2d) and the smooth deformations of a
droplet to order lambda = pi/w: displacements of its wall at two points that are seen from the center at the angle phi have the covariance d_c^2 lambda g(phi)/(4 pi),
g = cos(phi)/4 - (pi - phi) sin(phi)/2, and the mean contact distance grows by the factor 1 + 3 lambda/(16 pi).

The field is that of the Yang-Lee edge of the infinite plane.  The levels are computed at complex mass, exp(i phim), where they are isolated, up to a truncation level and then
extrapolated.  The results must not depend on the circumference nor on phim.  Phases are given for arg w > 0.

    python calculations/yang_lee_edge/field_theory_2d/circle.py             20 s: two values of phim, three circumferences
    python calculations/yang_lee_edge/field_theory_2d/circle.py --table     the contact distance at ten fields: first four critical points of the gas, and six other fields
                                                             (5 min) -> build/field_theory_2d/contact_distance.csv, compared with data/field_theory_2d/contact_distance.csv
"""
import csv
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.yang_lee_edge.field_theory_2d import eigenstates as S
from calculations.yang_lee_edge.edge_pressure import disks, exact, polar
from critical_droplets.solver.edge import free_energy
from critical_droplets.solver.inputs import DATA, NUMBERS, output

SB, DEG, Q = 1.357838341706595, np.pi / 180, NUMBERS['ising2d']
YC = NUMBERS['hard_spheres']['Yc_d2'][0]
G_WEAK = lambda x: -SB * x - 0.0489532897203 * x**2 + 0.0388639290 * x**3 - 0.068362121 * x**4      # free energy and magnetization in weak field, start of the search
M_WEAK = lambda x: SB + 2 * 0.0489532897203 * x - 3 * 0.0388639290 * x**2 + 4 * 0.068362121 * x**3
NODES, WEIGHTS = np.polynomial.legendre.leggauss(60)
POINTS = {1: (0.1893530, 247.5, (-60., -55.), (8.5, 9.0, 9.6)),                      # |xi| and arg xi in degrees, values of phim, circumferences in units of the inverse mass
          2: (0.0931131, 256.687, (-70., -75.), (14., 15., 16.)), 3: (0.0617797, 260.25, (-78.,), (19., 20., 21.)), 4: (0.0462400, 262.2, (-80.,), (22.5, 24.))}
OTHERS = ((0.514, 61., -60.), (0.514, 55., -55.), (0.571, 67.5, -60.), (0.571, 60., -60.), (0.462, 67.5, -60.), (0.462, 60., -60.))            # |lambda|, its phase in degrees, phim
START, LEVELS = 12, list(range(8, 16))                                              # truncation at which the levels of the circle are identified; truncations for the extrapolation
LARGE = 13, list(range(11, 21))                                                     # the same for circumferences above 17


class Droplets:
    """gas of critical droplets on a circle at the field xi: law of one droplet and contact distance of the theory (lengths in units of the inverse mass, arg w < 0)"""

    def __init__(self, ax, phi):
        lam = self.lam = 2 * SB * ax * np.exp(1j * (phi - 180) * DEG)
        self.D = 2 / lam                                                            # 2R
        self.z = -1j * lam / (2 * np.pi) * np.exp(-np.pi / lam + Q['kappa'] * lam)
        self.d = self.D * (1 + Q['mu1'] * lam**(2 / 3) + Q['mu3'] * lam**(4 / 3))
        self.V = Q['v3'] * lam**(4 / 3) * self.D**2

    def integral(self, p, d, L):
        """I(p)"""
        lam, s, w = self.lam, L / 2 * NODES, L / 2 * WEIGHTS
        a = np.sqrt(d * d - s * s)
        first, second = d / a, -s * s / a**3                                        # derivatives of a with respect to d
        variance = self.V + d * d * lam / (8 * np.pi)
        factor = 1 + variance / 2 * (p * p * first**2 - p * second) - p * first * d * 3 * lam / (16 * np.pi)
        phi = np.arcsin(s / d)
        phi = np.pi - (phi[None] - phi[:, None])                                    # angle between the two contacts of one droplet
        phi = np.where(phi.real > np.pi, 2 * np.pi - phi, phi)
        g, e = np.cos(phi) / 4 - (np.pi - phi) / 2 * np.sin(phi), w * np.exp(-p * a)
        correlation = p * p * d * d * lam / (4 * np.pi) * np.einsum('i,j,ij->', e * first, e * first, g) / e.sum()**2
        return (e * factor).sum() * (1 + correlation)

    def pressures(self, L):
        """the two solutions of p = z I(p) that belong to the lowest levels"""
        found = []
        for x in np.linspace(-6, 1, 15):
            for y in np.linspace(-4, 4, 17):
                p = (x + 1j * y) / self.d
                for _ in range(60):
                    f = lambda p: p - self.z * self.integral(p, self.d, L)
                    h = 1e-5 / abs(self.d)
                    step = f(p) / ((f(p + h) - f(p - h)) / (2 * h))
                    p -= step / max(1, abs(step * self.d))
                    if abs(step * self.d) < 1e-10:
                        if all(abs(p - q) * abs(self.d) > 1e-6 for q in found):
                            found.append(p)
                        break
        return sorted(found, key=lambda p: -(p * L).real)[:2]

    def measured(self, p, L):
        """contact distance and weight from two pressures"""
        f = lambda d: np.log(p[0] / p[1]) - np.log(self.integral(p[0], d, L) / self.integral(p[1], d, L))
        a, b = self.d, self.d * 1.01
        fa, fb = f(a), f(b)
        while abs(b - a) > 1e-11 * abs(b):
            a, fa, b = b, fb, b - fb * (b - a) / (fb - fa)
            fb = f(b)
        return b, p[0] / self.integral(p[0], b, L)


def followed(frame, full, ax, phi, G, start=START, levels=LEVELS):
    """free energy per area G = E/L - ... of the level nearest to the predicted value, extrapolated in the truncation level"""
    found, _, _, U = frame.nearest(ax, phi, G, nv=8, it=6)
    k = int(np.argmin(abs(found - G)))
    energies, _, _, _ = S.nested(full, frame.h(ax, phi), U[:, k], start, levels, L0=9)
    return frame.inv(S.extrap_err(levels, energies)[0], 0)[0]


def without_droplets(ax, phi, r=8.):
    """the same for the vacuum on the short route, reached at the angle phi - 360 degrees"""
    frame = S.Frame(-20., r, START)
    found, M, _, _ = frame.nearest(ax, phi - 360, G_WEAK(ax * np.exp(1j * phi * DEG)), nv=8, it=6)
    k = int(np.argmin(abs(found - G_WEAK(ax * np.exp(1j * phi * DEG))) + 0.01 * abs(M - M_WEAK(ax * np.exp(1j * phi * DEG)))))
    return followed(frame, S.model(LEVELS[-1], 1).set(frame.m, r), ax, phi - 360, found[k])


def measure(name, ax, phi, angles, circumferences):
    """rows of d_c/2R, weight/law of one droplet, activity/Y_c for all values of phim and all circumferences; field ax exp(i phi)"""
    gas, G0, rows = Droplets(ax, phi), without_droplets(ax, phi), []
    print('%s: w = %.3f%+.3f i, theory d_c/2R = %s' % (name, *(lambda w: (w.real, w.imag))(np.conj(np.pi / gas.lam)), polar(np.conj(gas.d / gas.D))))
    print(' phim   circumference/|d_c|    d_c/2R                 weight/law of one droplet   activity/Y_c')
    for phim in angles:
        for r in circumferences:
            L, (start, levels) = r * np.exp(1j * phim * DEG), LARGE if r > 17 else (START, LEVELS)
            frame = S.Frame(phim, r, start)
            full = S.model(levels[-1], 1).set(frame.m, r)
            p = [L * (G0 - followed(frame, full, ax, phi, G0 - q / L, start, levels)) for q in gas.pressures(L)]
            d, z = gas.measured(p, L)
            rows.append(np.conj([d / gas.D, z / gas.z, z * d * d * np.exp(Q['Cv'] * gas.V / d**2) / YC]))
            print('  %.0f   %5.1f/%.3f           %s    %s      %s' % (phim, r, r / abs(gas.d), *map(polar, rows[-1])), flush=True)
    return gas, np.array(rows)


def table():
    fields = [('critical point %d' % n, *POINTS[n]) for n in POINTS]
    for size, phase, phim in OTHERS:
        ax, phi = size / (2 * SB), 180 + phase
        fields.append(('other field', ax, phi, (phim,), tuple(np.array([1.66, 1.72, 1.78]) * abs(Droplets(ax, phi).d))))
    stored = list(csv.reader(open(DATA / 'field_theory_2d' / 'contact_distance.csv', encoding='utf-8')))[1:] if (DATA / 'field_theory_2d' / 'contact_distance.csv').exists() else []
    difference, ratios = [], []
    with open(output('field_theory_2d/contact_distance.csv'), 'w', encoding='utf-8', newline='\n') as f:
        f.write('field,|lambda|,-arg lambda (degrees),theory |d_c/2R|,phase,measured |d_c/2R|,error,phase,error\n')
        for i, field in enumerate(fields):
            gas, x = measure(*field)
            theory, x = np.conj(gas.d / gas.D), x[:, 0]
            if field[0] == 'other field':
                ratios.append(x.mean() / theory)
            row = [abs(gas.lam), np.degrees(np.angle(gas.lam)), abs(theory), np.angle(theory), np.abs(x).mean(), np.abs(x).std(), np.angle(x).mean(), np.angle(x).std()]
            f.write('%s,%s\n' % (field[0], ','.join('%.4f' % v for v in row)))
            if stored:
                difference.append(max(abs(a - float(b)) for a, b in zip(row, stored[i][1:])))
    print('measured/calculated contact distance, mean of the six other fields: %.4f(%.0f) exp(%+.4f(%.0f) i)' % (np.abs(ratios).mean(), 1e4 * np.abs(ratios).std(), np.angle(ratios).mean(), 1e4 * np.angle(ratios).std()))
    if stored:
        print('largest difference to the stored values %.1e' % max(difference))


if __name__ == '__main__':
    if '--table' in sys.argv:
        sys.exit(table())
    gas, rows = measure('Yang-Lee edge', *POINTS[1])
    for name, m, x in zip(('d_c/2R', 'weight/law of one droplet', 'activity/Y_c'), rows.mean(0), rows.T):
        print('   mean %-26s %.4f(%.0f) exp(%+.4f(%.0f) i)' % (name, abs(m), 1e4 * np.std(abs(x)), np.angle(m), 1e4 * np.std(np.angle(x))))
    u, w = rows.mean(0)[0], np.conj(np.pi / gas.lam)
    Phi, _ = free_energy(exact(), Q['a'], 2)
    V = Q['v3'] * (np.pi / w)**(4 / 3) / u**2
    print('pressure (F_0 - F) d_c^2 in the plane with this contact distance, divided by the critical pressure of disks: %s' % polar(Phi * u**2 / disks(YC * np.exp(-Q['Cv'] * V), w, u)[2]))
