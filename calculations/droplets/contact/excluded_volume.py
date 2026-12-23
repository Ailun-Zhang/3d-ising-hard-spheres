"""Volume that one critical droplet denies to another in d = 3, continued to complex radius, with rough walls and to second order in 1/R.

Lengths in units of the exponential correlation length xi_e; omega = 1/(4 pi Sigma), about 0.75.  Two droplets exchange one particle of the metastable phase, whose
inverse range is kappa = 1 - mu1/R + mu2/R^2.  For a repulsion A e^(-kappa r) the excluded length is (ln A + gamma_E)/kappa; the attraction is defined by continuation,
ln A = ln|A| - i pi.  The mean contact distance 2R + X obeys

    kappa X + ln(1 + X/2R) = ln(12 pi K_0 Sigma R) + gamma_E - i pi + 2 b(R) + <ln Z>,
    <ln Z> = kappa^2 omega (2 ln R + 2 gamma_E - 11/6) + E.

b(R)     tail of one droplet relative to a flat wall: the droplet of phi^4 theory (critical_droplets/solver/bubble.py), its fluctuations at one loop, omega x(R)
         (droplet_tail.py), and a correction for the range kappa of the Ising class
E        normal-ordered mean over the capillary waves, modes l = 2 ... 6, sampled at complex R.  The exchange connects points of the two walls with the weight
         exp(-kappa |x-y|)/|x-y|
v        (d_c/2R)^3, where the variance of the contact distance and the correlation of two contacts of one droplet enter through the response of the critical activity of
         hard spheres (hard_sphere_response.py)

The constants.  The exponents (calculations/exponents) use the first set, in which nothing is measured in a magnet, the tests at the known exponents the second one.

                                                        phi^4 theory                      measured in magnets of the Ising class
    K_0        amplitude of two rough flat walls        0.76, one loop                    0.64(3)          calculations/droplets/walls
    mu1, mu2   range in the metastable phase            1.02, -0.677, the droplet         1.438, -1.1      ratios v_3 and Sigma chi/(xi_e M_0^2), series
    width      change of the tail with this range       0                                 1.5
    second     exchange of two particles                0                                 0.15(10)         free energy of the walls
    Sigma      tension, in units of xi_e                0.103 (xi_e/xi)^2                 0.1077           simulation
    xi_e/xi    ratio of the correlation lengths         1.0065, one loop                  1.0236           simulation

The tension 0.103 = Sigma xi^2 is that of the solution for the exponents, where it follows from the barrier.

Between three and four dimensions the droplet of phi^4 theory is solved numerically and gives the contact of smooth walls.  The effect of the rough walls on ln(d_c/2R) is the one in three dimensions
multiplied by 4 - d.

    python calculations/droplets/contact/excluded_volume.py           1 min: value at the Yang-Lee edge for both sets, contribution of each effect, errors
    python calculations/droplets/contact/excluded_volume.py --table   4 min: values for 4.5 < R/xi < 8.5, 0 < arg R < 0.4 and the fits  d_c = 2R + sum_k c_k (xi/R)^k, d = 3, 3.25, 3.5
"""
import csv
import json
import sys
from math import factorial, pi
from pathlib import Path

import numpy as np
from mpmath import mpc
from numpy.polynomial.legendre import leggauss
from scipy.special import lpmv

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.bubble import bubble
from critical_droplets.solver.gas import Gas3D
from critical_droplets.solver.inputs import DATA, NUMBERS, output

INPUTS = json.loads((DATA / 'exponents' / 'inputs.json').read_text(encoding='utf-8'))

GAMMA = np.euler_gamma
C_V, C_L = 4.627, {0: 11.546, 2: -1.262, 3: -0.003, 4: 0.425, 5: 0.324, 6: 0.034}   # response of the critical activity in d = 3, hard_sphere_response.py
P_V, P_L = -0.976, {0: -6.39, 2: 0.62, 3: -0.07, 4: -0.22, 5: -0.14, 6: 0.}         # response of the critical pressure, d_c defined by the critical activity
SECOND_MOMENT = np.sqrt(0.1077 / NUMBERS['barrier']['Sigma_xi2'][0])              # xi_e/xi, measured
MEASURED = dict(Sigma=0.1077, K0=0.64, mu1=1.438, mu2=-1.1, width=1.5, one_loop=1.0, second=0.15, extra=0.0, continuation=1.0)
# mu1 = (v3/2) Sigma chi/(xi_e M0^2);  mu2: half way between the truncations of chi(h) at first and second order;  width: change of the tail with mu1, from
# droplets in several potentials;  second: shift of X by the next exponential e^(-2l), from the free energy of the flat walls;  continuation: factor of the term -i pi
COUPLING, TENSION = INPUTS['coupling_d3'][0], 0.103                                 # u = 3 chi/(M_0^2 xi^3), zero of the beta function;  Sigma xi^2 of the solution for the exponents
ONE_LOOP_RATIO = (1 - (np.log(3) - 13 / 12) * 3 * COUPLING / (16 * pi))**-0.5       # xi_e/xi to one loop
THEORY = dict(Sigma=TENSION * ONE_LOOP_RATIO**2, K0=0.76, mu1=1.02, mu2=-0.677, width=0., second=0.)


class Roughness:
    """capillary waves h = sum a_lm Y_lm, variance of a_lm 1/[Sigma (l-1)(l+2)], on the caps of two spheres"""

    def __init__(self, lmax=6, samples=12000, seed=7, rings=14, angles=16, cap=1.25):
        x, w = leggauss(rings)
        theta = (x + 1) / 2 * cap
        phi = 2 * pi * (np.arange(angles) + .5) / angles
        self.theta, self.phi = np.repeat(theta, angles), np.tile(phi, rings)
        self.weight = np.repeat(w * cap / 2 * np.sin(theta), angles) * 2 * pi / angles
        Y, V = [], []
        for l in range(2, lmax + 1):
            for m in range(l + 1):
                q = np.sqrt((2 * l + 1) / (4 * pi) * factorial(l - m) / factorial(l + m)) * lpmv(m, l, np.cos(self.theta))
                for f in ([1.] if m == 0 else [np.sqrt(2) * np.cos(m * self.phi), np.sqrt(2) * np.sin(m * self.phi)]):
                    Y.append(q * f)
                    V.append(1 / ((l - 1) * (l + 2)))
        self.Y, self.sd, self.lmax = np.array(Y), np.sqrt(V), lmax
        self.a = np.random.default_rng(seed).normal(size=(2, samples, len(V)))
        self.coincident = sum((2 * l + 1) / (4 * pi * (l - 1) * (l + 2)) for l in range(2, lmax + 1))

    def average(self, R, gap, kappa, Sigma):
        """E, variance of ln Z, averages m_l of P_l over the region of contact"""
        c, s = np.cos(self.theta), np.sin(self.theta)
        height = gap + R * (1 - c)[:, None] + R * (1 - c)[None]
        lateral = R * R * (s[:, None]**2 + s[None]**2 - 2 * s[:, None] * s[None] * np.cos(self.phi[:, None] - self.phi[None]))
        r = np.sqrt(height * height + lateral + 0j)
        r = np.where(r.real < 0, -r, r)
        K = np.exp(-kappa * (r - gap)) / r * self.weight[:, None] * self.weight[None]
        K /= K.sum()
        L = []
        for i in range(0, self.a.shape[1], 4000):
            e = [np.exp(kappa * ((a[i:i + 4000] * self.sd / np.sqrt(Sigma)) @ self.Y)) for a in self.a]
            L += [np.log(np.einsum('ij,ij->i', x @ K, y)) for x, y in (e, [1 / q for q in e])]                      # h and -h
        L, mu = np.concatenate(L), K.sum(1)
        return L.mean() - kappa**2 * self.coincident / Sigma, ((L - L.mean())**2).mean(), [np.sum(mu * lpmv(0, l, c)) for l in range(13)]


def one_loop_tail(R):
    """x(R): fit of the calculated values by x1/R + x2/R^2 + x3/R^3"""
    rows = np.array([[float(v) for v in r.values()] for r in csv.DictReader(open(DATA / 'contact' / 'one_loop_tail.csv'))])
    c = np.linalg.lstsq(np.stack([rows[:, 0]**-k for k in (1, 2, 3)], 1), rows[:, 1], rcond=None)[0]
    return sum(v / R**(k + 1) for k, v in enumerate(c))


def classical_tail(R):
    """ln(B/2R) - kappa R for the droplet of phi^4 theory with the tail f_meta - f = B e^(-kappa r)/r"""
    B = bubble(3, R)
    return B.ln_B - np.log(2 * R) - B.mass * R


def contact(R, roughness, **change):
    """R in units of xi_e; returns v and its parts.  Without further arguments: with the measured constants"""
    q = {**MEASURED, **change}
    S, omega = q['Sigma'], 1 / (4 * pi * q['Sigma'])
    kappa = 1 - q['mu1'] / R + q['mu2'] / R**2
    b = classical_tail(R) - q['width'] * (q['mu1'] - 1 - .36 * omega) / R + q['one_loop'] * omega * one_loop_tail(R)
    X = 3.5 - 3.3j
    for _ in range(5):
        E, V, m = roughness.average(R, X, kappa, S)
        ln_Z = kappa**2 * omega * (2 * np.log(R) + 2 * GAMMA - 11 / 6) + E + q['extra']
        rhs = np.log(12 * pi * q['K0'] * S * R) + GAMMA - 1j * pi * q['continuation'] + 2 * b + ln_Z
        for _ in range(20):
            X -= (kappa * X + np.log(1 + X / (2 * R)) - rhs) / (kappa + 1 / (2 * R + X))
    G = sum((2 * l + 1) / (4 * pi * (l - 1) * (l + 2)) * m[l]**2 for l in range(2, roughness.lmax + 1)) - 1 / (8 * pi)
    d = 2 * R + X + q['second'] - 2 * G / (S * R)
    variance = (pi**2 / 6 + V) / (kappa + 1 / d)**2 - omega
    W = {0: -omega / 2, **{l: (2 * l + 1) / (4 * pi * (l - 1) * (l + 2) * S) * m[l]**2 for l in range(2, 7)}}
    response = C_V * variance + sum(C_L[l] * W[l] for l in C_L)
    pressure = P_V * variance + sum(P_L[l] * W[l] for l in P_L)
    return dict(v=(d / (2 * R))**3 * np.exp(response / d**2), kappa=kappa, X=X, E=E, response=response / d**2, pressure=1 + pressure / d**2, variance=variance / d**2)


def in_theory(r, roughness, **change):
    """v with the constants of phi^4 theory;  r = R/xi"""
    return contact(r / ONE_LOOP_RATIO, roughness, **{**THEORY, **change})['v']


def smooth_walls(d, r, Sigma):
    """ln(d_c/2R) from the attraction of smooth walls and the droplet of phi^4 theory in d dimensions"""
    g = np.log(bubble(d, r).excluded_volume(Sigma)) / d - np.log(2 * r)
    leading = np.log(1 + (np.log(12 * Sigma) + GAMMA - 1j * pi + (d - 1) / 2 * np.log(pi * r)) / (2 * r))
    return g + 2j * pi / d * np.round((leading - g).imag * d / (2 * pi))


def series(r, distance):
    """c_0 ... c_3 of d_c = 2R + sum_k c_k R^(-k) for values of d_c/2R"""
    return np.linalg.lstsq(np.stack([r**-k for k in range(4)], 1), 2 * r * (distance - 1), rcond=None)[0]


def summed(r, c):
    """d_c/2R from the series"""
    return 1 + sum(q * r**-k for k, q in enumerate(c)) / (2 * r)


def without_fluctuations(R):
    """exchange of one particle between large droplets, and between two droplets of phi^4 theory"""
    r = R * SECOND_MOMENT                                                            # solved_droplet.py uses the second-moment length
    solved = complex(Gas3D(contact='solved').distance(mpc(r.real, r.imag))[0])
    return (1 + (np.log(12 * pi * MEASURED['Sigma'] * R) + GAMMA - 1j * pi) / (2 * R))**3, (solved / (2 * r))**3


def effects(R, roughness):
    """(d_c/2R)^3 with one effect after the other"""
    one_loop = dict(mu1=1.02, mu2=-.677, width=0., second=0.)                       # range of the exchange in phi^4 theory
    large, solved = without_fluctuations(R)
    return {'sharp walls': 1., 'exchange of one particle': large, 'profile of the droplet in phi^4 theory': solved,
            'fluctuations to one loop, K_0 = 0.76': contact(R, roughness, K0=.76, **one_loop)['v'], 'measured attraction of rough walls, K_0 = 0.64': contact(R, roughness, **one_loop)['v'],
            'longer range in the metastable phase': contact(R, roughness, second=0.)['v'], 'exchange of two particles': contact(R, roughness)['v']}


def polar(z):
    return '%.2f exp(%+.2f i)' % (abs(z), np.angle(z))


def plain(c):
    return ',  '.join('%.2f%+.2f i' % (z.real, z.imag) for z in c)


EDGE = {3: (5.50, 0.184, 0.103), 3.25: (5.46, 0.1026, 0.098), 3.5: (5.37, 0.0511, 0.107)}                          # |R/xi|, arg R, and tension at the edge of the solutions for the exponents


def table(roughness):
    """series for the contact distance, d = 3 with both sets of constants and d > 3, against the stored ones"""
    r, new = np.array([m * np.exp(1j * a) for m in (4.5, 5., 5.517, 6., 7., 8.5) for a in (0., .1, .2, .3, .4)]), {}
    stored = {'theory': INPUTS['contact']['3'], 'measured': NUMBERS['contact']['series']}
    for name, volume in (('theory', lambda x: in_theory(x, roughness)), ('measured', lambda x: contact(x / SECOND_MOMENT, roughness)['v'])):
        v = np.array([volume(x) for x in r])
        print('d = 3, constants %s' % {'theory': 'of phi^4 theory', 'measured': 'measured in magnets'}[name])
        for i in range(0, 30, 5):
            print('   |R|/xi = %.2f: ' % abs(r[i]) + '  '.join(polar(x) for x in v[i:i + 5]))
        c, used = series(r, np.exp(np.log(v) / 3)), [complex(*q) for q in stored[name]]
        print('   d_c = 2R + sum_k c_k R^(-k), c = %s;  largest relative error of v: %.4f' % (plain(c), np.abs(summed(r, c)**3 / v - 1).max()))
        print('   series used in the calculations, %s: largest relative difference to this table %.4f' % (name, np.abs(summed(r, used)**3 / v - 1).max()))
        new[name] = c
    ln_ratio, rough, worst = {}, complex(*INPUTS['roughness']), 0.
    for d, (size, turn, Sigma) in EDGE.items():
        r = np.array([size * f * np.exp(1j * turn * t) for f in (.94, 1., 1.07, 1.15, 1.3, 1.5, 1.8) for t in (0., .5, 1., 1.3)])
        g = np.exp([smooth_walls(d, x, Sigma) for x in r])
        c, z = series(r, g), size * np.exp(1j * turn)
        ln_ratio[d], new[d] = np.log(summed(z, c)), c
        if d == 3:
            factor = np.log(in_theory(z, roughness)) - 3 * ln_ratio[3]
            print('roughness of the walls in ln v, d = 3 at the edge: %+.4f %+.4f i;   stored %+.4f %+.4f i' % (factor.real, factor.imag, rough.real, rough.imag))
            continue
        used = [complex(*q) for q in INPUTS['contact']['%g' % d]]
        worst = max(worst, np.abs(summed(r, used)**d / g**d - 1).max())
        print('d = %g, smooth walls: c = %s;  largest relative difference of the stored series %.4f;  with rough walls at the edge v = %s' % (
            d, plain(c), np.abs(summed(r, used)**d / g**d - 1).max(), polar(np.exp(d * ln_ratio[d] + d * (4 - d) / 3 * factor))))
    print('d > 3: largest relative difference to the stored series %.4f' % worst)
    new = {'c, ' + str(k): [[x.real, x.imag] for x in v] for k, v in new.items()} | {'roughness': [factor.real, factor.imag]}
    output('contact/excluded_volume.json').write_text(json.dumps(new, indent=1) + '\n', newline='\n')


def edge():
    """R at the Yang-Lee edge in units of xi_e, |w| = 13.1"""
    return np.sqrt(3 * 13.1 / (4 * pi * NUMBERS['barrier']['Sigma_xi2'][0])) / SECOND_MOMENT * np.exp(1j * pi * (NUMBERS['ising3d']['Delta'] - 1.5))


if __name__ == '__main__':
    rough = Roughness()
    if '--table' in sys.argv:
        table(rough)
        sys.exit()
    R = edge()
    z = contact(R, rough)
    print('Yang-Lee edge, R/xi_e = %.3f exp(%.4f i): v = (d_c/2R)^3 = %s with the measured constants, %s with those of phi^4 theory' % (
        abs(R), np.angle(R), polar(z['v']), polar(in_theory(R * SECOND_MOMENT, rough))))
    print('   kappa = %.2f%+.2f i, X = %.2f%+.2f i, E = %.2f%+.2f i, response of the spheres %.3f' % (*(f(z[k]) for k in ('kappa', 'X', 'E') for f in (np.real, np.imag)), z['response'].real))
    print('fluctuations of the contact at second order: variance of the contact distance %.3f d_c^2; the critical pressure changes by the factor %.4f exp(%+.4f i)' % (abs(z['variance']), abs(z['pressure']), np.angle(z['pressure'])))
    print('one effect after the other')
    for name, v in effects(R, rough).items():
        print('   %-46s %s' % (name, polar(v)))
    print('errors')
    budget = [('amplitude of the walls K_0 = 0.64(3)', dict(K0=.67), dict(K0=.61)), ('range of the exchange, first order', dict(mu1=1.338), dict(mu1=1.538)), ('range of the exchange, second order', dict(mu2=0.), dict(mu2=-2.2)),
              ('tail of the finite droplet', dict(width=1.1 - .3 / .17), dict(width=1.9 + .3 / .17)), ('one-loop function of the tail, 50 per cent', dict(one_loop=.5), dict(one_loop=1.5)),
              ('second exponential', dict(second=.25), dict(second=.05)), ('average over the roughness', dict(extra=.05), dict(extra=-.05)), ('tension', dict(Sigma=.1080), dict(Sigma=.1074))]
    total = [0.02**2 + 0.05**2, 0.04**2]
    for name, up, down in budget:
        ratio = contact(R, rough, **up)['v'] / contact(R, rough, **down)['v']
        e = abs(np.log(abs(ratio))) / 2, abs(np.angle(ratio)) / 2
        total = [t + x * x for t, x in zip(total, e)]
        print('   %-46s %4.1f per cent   %.3f' % (name, 100 * e[0], e[1]))
    print('   %-46s %4.1f per cent   %.3f' % ('omitted orders of 1/R, residue in the field', 100 * np.hypot(.02, .05), .04))
    print('   %-46s %4.1f per cent   %.3f' % ('all in quadrature', 100 * total[0]**.5, total[1]**.5))
