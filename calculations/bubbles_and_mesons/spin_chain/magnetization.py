"""Magnetization of the Ising chain after a sudden reversal of the field, and the interaction of the bubbles (g = 0.75, h = 0.06; the example of Johansen, Recati, Carusotto, and Biella,
arXiv:2508.13780).

1.  Independent bubbles.  A bubble with n sites has the amplitude psi_n(t).  It obeys the equation of two walls that the field pushes apart, with the source h M_0 g^n/2 of new bubbles.
    If the bubbles do not notice each other, the density of the true vacuum is sum_n n |psi_n|^2.  The authors replace the matrix elements of the field by their limit for walls far
    apart, a linear potential.  The exact matrix elements to first order in h (field_matrix) give another result for a single bubble.  The remaining difference to the exact
    magnetization is the interaction.
2.  Gas of bubbles.  The amplitude of two bubbles follows from the equation of four walls.  They are fermions; the true vacuum pushes, and the strip between the bubbles pulls them
    together, so that the strip is a meson.  The amplitude is the antisymmetric product of two bubbles plus a correction, which is calculated on a grid of N^3 points for the positions
    relative to the last wall.  The square of its ratio to independent bubbles is the pair correlation.  With it and with the amplitude of one bubble in the exact state the gas on a
    line is solved exactly.

    python calculations/bubbles_and_mesons/spin_chain/magnetization.py              30 s: both parts, the gas at time 5
    python calculations/bubbles_and_mesons/spin_chain/magnetization.py 10 15 20     25 min: the gas at these times
    python calculations/bubbles_and_mesons/spin_chain/magnetization.py --run        3 min: the exact magnetization up to time 20 and the amplitudes of single bubbles again
"""
import copy
import sys
from pathlib import Path

import numpy as np
import scipy.fft as sf
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.spin_chain.chain import field_matrix, magnetization, omega, survival, vacuum
from critical_droplets.solver.inputs import DATA, NUMBERS, low_priority, output

G, H = 0.75, 0.06
EPS, M0 = NUMBERS['spin_chain']['energy_difference']['%g, %g' % (G, H)][0], magnetization(G)
EPS0 = 2 * H * M0                                                                   # leading order in h, used by the authors and in the equation of four walls
FOLDER = DATA / 'bubbles_and_mesons'
GRID = {5: 128, 10: 160, 15: 224, 20: 280}                                          # time: points of the grid in one direction


class Bubble:
    """a single bubble with n = 1 ... size sites and total momentum zero"""

    def __init__(self, eps, exact=False, size=600):
        q, n = 2 * np.pi * np.arange(16384) / 16384, np.arange(1, size + 1)
        hop = np.fft.ifft(2 * omega(q, G)).real
        self.n, self.kinetic = n, hop[np.abs(n[:, None] - n[None, :])] - hop[n[:, None] + n[None, :]]
        potential = -np.diag(eps * n)
        if exact:
            V = field_matrix(G, size=400)
            potential[:len(V), :len(V)] -= H * M0 * V
        self.source = 0.5 * H * M0 * G ** n.astype(float)
        self.E, self.u = np.linalg.eigh(self.kinetic + potential)

    def amplitude(self, t):
        return self.u @ ((self.source @ self.u) * (np.exp(-1j * self.E * t) - 1) / self.E)

    def magnetization(self, t):
        """from the conservation of the energy: h M_0 - h m = kinetic energy"""
        psi = self.amplitude(t)
        return M0 - (psi.conj() @ (self.kinetic @ psi)).real / H


def four_walls(bubble, time, N, dt=0.1):
    """amplitudes of two bubbles with s1 and s2 sites, w sites apart, as an array [s1 - 1, w - 1, s2 - 1]; walls are farther apart than N/2 only if they have not met"""
    y = np.arange(N, dtype=np.int32)
    y[N // 2:] -= N
    x1, x2, x3 = np.meshgrid(y, y, y, indexing='ij', sparse=True)                   # the fourth wall is at zero
    order = np.sort(np.stack(np.broadcast_arrays(x1, x2, x3, np.int32(0)), -1).astype(np.int16), axis=-1)
    true = (order[..., 1] - order[..., 0] + order[..., 3] - order[..., 2]).astype(np.float32)               # length of true vacuum and of the strip between the bubbles
    strip = (order[..., 2] - order[..., 1]).astype(np.int16)
    del order
    k = np.arange(N)
    step = np.exp(-1j * dt * omega(2 * np.pi * k / N, G)).astype(np.complex64)
    kinetic = step[:, None, None] * step[None, :, None] * step[None, None, :] * step[(k[:, None, None] + k[None, :, None] + k[None, None, :]) % N]
    half = np.exp(0.5j * dt * EPS0 * true).astype(np.complex64)
    differences = np.arange(-(N - 1), N)

    def odd(f):
        """odd function of the difference of two positions"""
        return (np.sign(differences) * np.concatenate([[0], f])[np.abs(differences)]).astype(np.complex64)
    creation = odd(bubble.source.astype(complex))

    def source(t):
        """what the equation of four walls contains beyond two independent bubbles; three ways to pair the walls, with the sign of the permutation"""
        single, total = odd(bubble.amplitude(t)), np.zeros((N, N, N), np.complex64)
        for sign, d1, d2 in ((1, x2 - x1, -x3), (-1, x3 - x1, -x2), (1, -x1, x3 - x2)):
            a, b, l1, l2 = single[d1 + N - 1], single[d2 + N - 1], np.abs(d1), np.abs(d2)
            total += sign * EPS0 * (l1 + l2 - true) * (a * b)
            beside = l1 + l2 == true                                                # the two pairs of walls lie side by side: nothing to correct
            nested = ~beside & ((l1 == strip) | (l2 == strip))                      # one pair inside the other; otherwise they cross
            for new, old, inner in ((creation[d1 + N - 1], b, l1 <= l2), (creation[d2 + N - 1], a, l2 <= l1)):
                total -= sign * new * old * (2 * (nested & inner) + 1 * (nested & ~inner) + 1 * ~(beside | nested)).astype(np.float32)      # inside true vacuum the source changes its sign
        return total

    correction, now = np.zeros((N, N, N), np.complex64), source(0.0)
    for i in range(round(time / dt)):
        correction = half * (correction - 0.5j * dt * now)
        correction = half * sf.ifftn(sf.fftn(correction, overwrite_x=True) * kinetic, overwrite_x=True)
        now = source((i + 1) * dt)
        correction -= 0.5j * dt * now
    s1, w, s2 = np.arange(1, min(100, N // 3) + 1)[:, None, None], np.arange(1, min(80, N // 2 - 2) + 1)[None, :, None], np.arange(1, min(100, N // 3) + 1)[None, None, :]
    z = np.concatenate([[0], bubble.amplitude(time)])
    product = z[s1] * z[s2] - z[s1 + w] * z[w + s2] + z[s1 + w + s2] * z[w]
    return np.where(s1 + w + s2 < N // 2, correction[(-s2 - w - s1) % N, (-s2 - w) % N, -s2 % N], 0) + product


def correlation(two, one, edge):
    """square of the ratio to independent bubbles; one, if the outer walls are at least `edge` apart"""
    s, w = np.arange(1, two.shape[0] + 1), np.arange(1, two.shape[1] + 1)
    single = np.abs(one[:len(s)]) ** 2
    pairs = (single[:, None] * single[None, :])[:, None, :]
    S = np.where(pairs > 1e-22, np.abs(two) ** 2 / np.where(pairs > 1e-22, pairs, 1), 1.0)
    return np.where(s[:, None, None] + w[None, :, None] + s[None, None, :] >= edge, 1.0, S)


def density_of_true_vacuum(weights, S):
    """gas on a line with the weights of single bubbles and the correlation S of neighbors: the pressure p follows from the largest eigenvalue of the transfer matrix"""
    s, w, root = np.arange(1, len(weights) + 1), np.arange(1, S.shape[1] + 1), np.sqrt(weights)

    def matrix(p):
        q = np.exp(-p)
        e = np.exp(-p * s / 2) * root
        return e[:, None] * e[None, :] * ((S * q ** w[None, :, None]).sum(1) + q ** (len(w) + 1) / (1 - q))
    p = brentq(lambda p: np.linalg.eigvalsh(matrix(p))[-1] - 1, 0.3 * weights.sum(), 4 * weights.sum(), xtol=1e-14)
    v = np.linalg.eigh(matrix(p))[1][:, -1]
    slope = v @ (matrix(p * (1 + 1e-6)) - matrix(p * (1 - 1e-6))) @ v / (2e-6 * p)
    return np.sum(v * v * s) / -slope


def exact_bubble(t, reference):
    """amplitude of one bubble in the exact state at time t (as in false_vacuum.py), and the magnetization of independent bubbles with this amplitude"""
    d = np.load(FOLDER / 'one_bubble_sudden_field.npz')
    one, N = d['one_%d' % t], 2048
    psi = np.zeros(N, complex)
    psi[1:len(one)], psi[-1:-len(one):-1] = one[1:], -one[1:]
    k = 2 * np.pi * np.arange(N) / N
    psi = np.fft.ifft(np.fft.fft(psi) * np.exp(1j * sum(2 * omega(k, g) for g in d['fields']) * float(d['dt'])))[1:400]           # without the motion during the freezing
    n = np.arange(1, 400)
    psi = psi if np.vdot(reference[:399], psi).real > 0 else -psi
    return psi, M0 + 2 * np.sum(0.5 * M0 * G**n * psi).real, np.sum(n * np.abs(psi) ** 2)       # amplitude; magnetization without and density of the true vacuum


def run_again(exact):
    """the magnetization and the amplitudes of single bubbles from the time evolution, compared with the stored ones"""
    before = vacuum(G)
    state, rows, known = copy.deepcopy(before), [(0.0, -before.order_parameter(), 0.0)], np.load(FOLDER / 'one_bubble_sudden_field.npz')
    state.bond, state.cut, amplitudes = 400, 1e-10, {}

    def report(s, t):
        rows.append((t, -s.order_parameter(), survival(before, s)))
        if round(t) in GRID and abs(t - round(t)) < 1e-6:
            frozen = copy.deepcopy(s)
            frozen.cut = 1e-11
            amplitudes['fields'], amplitudes['dt'] = frozen.without_field(G)
            amplitudes['one_%d' % round(t)] = frozen.amplitudes(1, 1)[0]
    state.evolve(lambda t: G, lambda t: H, 20, 0.05, report, every=10)
    np.savez_compressed(output('bubbles_and_mesons/one_bubble_sudden_field.npz'), **amplitudes)
    with open(output('bubbles_and_mesons/sudden_field.csv'), 'w', encoding='utf-8', newline='\n') as f:
        f.write('time,magnetization,logarithm of the probability of the false vacuum per site\n')
        np.savetxt(f, np.array(rows), '%.1f,%.8f,%.8f', newline='\n')
    print('exact magnetization again up to time 20: largest difference to the stored values %.1e;  amplitude of one bubble, relative difference %.1e'
          % (max(abs(m - exact(t)) for t, m, _ in rows), max(np.abs(np.abs(amplitudes[k]) - np.abs(known[k])).max() / np.abs(known[k]).max() for k in amplitudes if k.startswith('one'))))


if __name__ == '__main__':
    low_priority()
    record = np.loadtxt(FOLDER / 'sudden_field.csv', delimiter=',', skiprows=1)
    exact = lambda t: np.interp(t, record[:, 0], record[:, 1])
    if '--run' in sys.argv:
        run_again(exact)
    linear, first_order = Bubble(EPS0), Bubble(EPS, exact=True)
    print('time   exact     independent bubbles   single bubble to first order   difference = single bubble + interaction')
    for t in (5, 10, 15, 20, 25, 30):
        m, a, b = exact(t), linear.magnetization(t), first_order.magnetization(t)
        print('%3d    %.4f    %.4f                %.4f                         %.4f     = %.4f        + %.4f' % (t, m, a, b, m - a, b - a, m - b))
    print('\ntime   exact     gas of bubbles with the correlation of four walls   difference')
    rows = []
    for t in [int(x) for x in sys.argv[1:] if x.isdigit()] or [5]:
        two, one = four_walls(linear, t, GRID[t]), linear.amplitude(t)
        psi, coherent, density = exact_bubble(t, one)
        S = correlation(two, one, GRID[t] // 2)
        m = coherent - 2 * M0 * density_of_true_vacuum(np.abs(psi[:len(two)]) ** 2, S)
        rows.append((t, m))
        print('%3d    %.4f    %.4f    %+.4f' % (t, exact(t), m, m - exact(t)), flush=True)
    with open(output('bubbles_and_mesons/gas_with_mesons.csv'), 'w', encoding='utf-8', newline='\n') as f:
        f.write('time,magnetization\n')
        f.writelines('%d,%.5f\n' % row for row in rows)
