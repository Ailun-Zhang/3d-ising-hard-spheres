"""Distances of two bubbles in the false vacuum of the Ising chain, compared with the energies of the mesons in the true vacuum.

The two outer walls of a pair of bubbles never meet, and each moves in a constant force.  Their energy -eps r and their total momentum are therefore conserved, where r is the distance of
the centers of the two bubbles.  The strip between the bubbles has the opposite energy eps r and the momentum P = eps Dt, where Dt is the difference of the times at which the bubbles
appear.  The amplitude of two bubbles (false_vacuum.py) is projected onto the states of the outer walls with given r and Dt.  The result divided by its value for independent bubbles is
the pair correlation S(r, Dt).  Possible distances are r = m - 2 <omega>/eps with integer m, because the energies of a pair of walls on the lattice form a ladder.

Prediction:  S = sum_n delta(N(eps r) - n), with the energies E_n(P) of the mesons.  A finite time smears each line.  Its shape follows from the amplitude of a single bubble in the same
state, so that nothing is adjusted.

    python calculations/bubbles_and_mesons/spin_chain/distances.py                 5 s: distances at equal times of birth (Table I) and for Dt = 1 ... 4
    python calculations/bubbles_and_mesons/spin_chain/distances.py --map           30 s: correlation for the map in paper 3, with the changes for a smaller bond dimension and a slower switching,
                                                                      written to build/bubbles_and_mesons/pair_correlation.csv
    python calculations/bubbles_and_mesons/spin_chain/distances.py --chain 0.8 0.05   1 s: predicted distances E_n/eps for other fields g < 1 and h (units J = 1); for the chains of the paper within 1 %
"""
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.spin_chain.chain import magnetization, mean_energy, mesons, omega, strip
from critical_droplets.solver.inputs import NUMBERS, output

CHAIN, N = NUMBERS['spin_chain'], 512
MOMENTA = 2 * np.pi * np.arange(N) / N
MOMENTA = np.where(MOMENTA >= np.pi, MOMENTA - 2 * np.pi, MOMENTA)


def integral(f, x, start=0.0):
    """int_start^x f(k) dk at the points x"""
    fine = np.linspace(-2 * np.pi, 4 * np.pi, 48001)
    y = f(fine)
    total = np.concatenate([[0], np.cumsum((y[1:] + y[:-1]) / 2 * np.diff(fine))])
    return np.interp(x, fine, total - np.interp(start, fine, total))


class Pair:
    """two bubbles in one state of the chain"""

    def __init__(self, state, smallest=6):
        self.g, self.h, self.one, self.two, self.smallest = state['g'], state['h'], state['one'], state['two'], smallest
        self.eps = CHAIN['energy_difference']['%g, %g' % (self.g, self.h)][0]
        self.fields, self.dt, self.start = state['fields'], state['dt'], 2 * mean_energy(self.g) / self.eps
        self.offset, self.known = np.ceil(self.start) - self.start, {}              # possible distances: offset + integer

    def motion(self, energy):
        """phase of free walls during the step in which the transverse field is lowered"""
        return sum(energy(g) for g in self.fields) * self.dt

    def weight(self, Dt, r):
        """probability of two bubbles with these distances in time and space"""
        a, P, eps, g = self.smallest, Dt * self.eps, self.eps, self.g
        s = np.arange(a, self.two.shape[0])
        s1, s2 = np.meshgrid(s, s, indexing='ij')
        gaps = np.arange(1, self.two.shape[1])
        table = np.zeros((len(gaps), N), complex)                                   # amplitude against the distance of the outer walls, for each number of sites between the bubbles
        values = self.two[a:, 1:, a:].transpose(1, 0, 2) * np.exp(-0.5j * P * (s1 - s2))
        for i, w in enumerate(gaps):
            size = (s1 + s2 + w).ravel()
            table[i] = np.bincount(size, values[i].real.ravel(), N)[:N] + 1j * np.bincount(size, values[i].imag.ravel(), N)[:N]
        k = MOMENTA
        free = self.motion(lambda g: omega(P / 2 + k, g) + omega(P / 2 - k, g))
        potential = integral(lambda k: omega(P / 2 + k, g) + omega(P / 2 - k, g), k)
        states = np.exp(1j * (np.outer(r, k) + potential / eps + free)) / N         # complex conjugate wave functions of the outer walls with the energy -eps r
        return np.sum(np.abs(states @ np.fft.fft(table, axis=1).T) ** 2, axis=1)

    def single(self, Dt):
        """product of the amplitudes of two independent bubbles against the momentum K of the outer walls, and its norm"""
        if Dt not in self.known:
            P, eps, g, n = Dt * self.eps, self.eps, self.g, np.arange(self.smallest, len(self.one))
            K = -1.0 + np.pi * np.arange(2 * N) / N                                 # the momentum of a wall is eps times its age, so that the cut lies at negative ages
            amplitude = lambda k: (np.exp(-1j * np.outer(k, n)) @ self.one[n]) * np.exp(1j * self.motion(lambda x: 2 * omega(k, x)) + 1j * integral(lambda x: 2 * omega(x, g), k) / eps)
            both = amplitude(K + P / 2) * amplitude(K - P / 2)
            self.known[Dt] = K, both, np.sum(np.abs(both) ** 2) / (2 * N)
        return self.known[Dt]

    def line(self, Dt, distance, r):
        """shape of the line of a meson with E_n/eps = distance"""
        K, both, norm = self.single(Dt)
        return np.abs(np.exp(-1j * np.outer(distance - r, K)) @ both / (2 * N)) ** 2 / norm

    def correlation(self, Dt, r):
        return self.weight(Dt, r) / self.single(Dt)[2]

    def levels(self, Dt, number=30):
        """energies E_n/eps of the strip between the bubbles and the weights 1/(eps dN/dE) of the lines, from the wave functions"""
        P, eps, g = Dt * self.eps, self.eps, self.g
        E, phi = strip(g, eps, P)
        w, k = np.arange(1, len(phi) + 1), np.pi * (np.arange(2048) - 1024) / 1024
        potential, weights = integral(lambda k: omega(P / 2 + k, g) + omega(P / 2 - k, g), k), []
        for n in range(number):
            free = np.array([np.mean(np.cos(k * x - (E[n] * k - potential) / eps)) for x in w])     # the same without the contact of the walls
            j = np.argmax(np.abs(free) * (w > 2))
            near = slice(max(j - 1, 2), j + 4)
            weights.append(np.sum(phi[near, n] ** 2) / np.sum(free[near] ** 2))
        return E[:number] / eps, np.array(weights)

    def prediction(self, Dt, r, positions=None, number=30):
        """sum over the mesons; `positions` replaces the lowest distances E_n/eps"""
        distance, weight = self.levels(Dt, number)
        if positions is not None:
            distance[:len(positions)] = positions
        return sum(w * self.line(Dt, d, r) for d, w in zip(distance, weight))

    def distances(self, Dt=0.0, number=5):
        """positions of the lowest lines: position and height of each are free, their shape is fixed"""
        start, weight = self.levels(Dt)
        near, far = self.offset + np.arange(int(start[0]) - 4, int(start[number - 1]) + 4), self.offset + np.arange(48, 60)
        S = self.weight(Dt, np.concatenate([near, far]))
        S = S[:len(near)] / S[len(near):].mean()
        higher = sum(weight[n] * self.line(Dt, start[n], near) for n in range(number, 30))
        model = lambda x: higher + sum(x[number + n] * weight[n] * self.line(Dt, x[n], near) for n in range(number))
        return least_squares(lambda x: model(x) - S, np.concatenate([start[:number], np.ones(number)]), x_scale=np.repeat([0.3, 0.2], number)).x[:number]


def meson_distances(pair, Dt, number=5):
    """E_n(P)/eps: matrix elements to first order in the field, corrected by the difference to the measured energies at P = 0"""
    measured = np.array(CHAIN['meson_energies']['%g, %g' % (pair.g, pair.h)][:number])
    shift = measured - mesons(pair.g, pair.h, pair.eps, 0.0, number)
    return (mesons(pair.g, pair.h, pair.eps, Dt * pair.eps, number) + shift) / pair.eps


def predicted(g, h, number=5):
    """energy difference of the vacua, 2 M_0 h, and distances E_n/eps of two bubbles for any chain in the ordered phase, with the matrix elements to first order in h"""
    eps = 2 * magnetization(g) * h
    return eps, mesons(g, h, eps, number=number) / eps


def comparison(pair, number=5):
    r, E = pair.distances(0.0, number), meson_distances(pair, 0.0, number)
    print('   n                                 ' + ''.join('%9d' % (n + 1) for n in range(number)))
    print('   distance of two bubbles r_n       ' + ''.join('%9.2f' % x for x in r))
    print('   energy of the meson E_n/eps       ' + ''.join('%9.2f' % x for x in E))
    return r, E


if __name__ == '__main__':
    if '--chain' in sys.argv:
        g, h = map(float, sys.argv[sys.argv.index('--chain') + 1:][:2])
        eps, r = predicted(g, h)
        print('g = %g, h = %g:  energy difference of the vacua per site %.4f;  a bubble at its birth is %.1f sites wide;  distances of two bubbles %s sites' % (g, h, eps, 2 * omega(0, g) / eps, ', '.join('%.1f' % x for x in r)))
        sys.exit()
    from calculations.bubbles_and_mesons.spin_chain.false_vacuum import load
    pair = Pair(load('two_bubbles'))
    if '--map' in sys.argv:
        others = [Pair(load(name)) for name in ('two_bubbles_smaller_bond', 'two_bubbles_slower_switching')]
        r = pair.offset + np.arange(2, 62)
        table = []
        for Dt in np.arange(0, 15.01, 0.5):
            S = [p.correlation(Dt, r) for p in (pair, *others)]
            S = [s / s[r > 48].mean() for s in S]
            table.append(np.column_stack([r, np.full(len(r), Dt), S[0], S[1] - S[0], S[2] - S[0], pair.prediction(Dt, r, meson_distances(pair, Dt, 8))]))
        table = np.vstack(table)
        with open(output('bubbles_and_mesons/pair_correlation.csv'), 'w', encoding='utf-8', newline='\n') as f:
            f.write('distance in space,distance in time,correlation,change for a smaller bond dimension,change for a slower switching,prediction\n')
            np.savetxt(f, table, '%.4f,%.2f,%.5f,%.5f,%.5f,%.5f', newline='\n')
        inside = (table[:, 0] > 12) & (table[:, 0] < 42)
        print('correlation, rms:  smaller bond dimension %.3f, slower switching %.3f;  exact - predicted for 12 < r < 42: %.3f'
              % (*np.sqrt(np.mean(table[table[:, 0] > 12, 3:5] ** 2, axis=0)), np.sqrt(np.mean((table[inside, 2] - table[inside, 5]) ** 2))))
    print('g = %g, h = %g, time 40, eps = %.5f.  A bubble at its birth is 2 omega(0)/eps = %.1f sites wide' % (pair.g, pair.h, pair.eps, 2 * omega(0, pair.g) / pair.eps))
    r, E = comparison(pair)
    largest = [max(abs(r - E))]
    print('\nbirths separated by the time Dt: distances of the bubbles and energies E_n(P)/eps of mesons with the momentum P = eps Dt')
    for Dt in (1.0, 2.0, 3.0, 4.0):
        r, E = pair.distances(Dt), meson_distances(pair, Dt)
        largest.append(max(abs(r - E)))
        print('   Dt = %g   ' % Dt + '   '.join('%.2f %.2f' % x for x in zip(r, E)))
    print('largest difference of the 25 distances: %.3f sites' % max(largest))
