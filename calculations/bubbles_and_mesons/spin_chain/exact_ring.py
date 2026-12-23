"""Tests of the calculations for the spin chain with the full state vector of a ring.

1.  Mesons.  The levels of a ring of 14 and 16 spins in a field, with total momentum zero, are compared with the energies of two walls in a linear potential and with the corrected
    matrix elements of the field (chain.py).  The Lanczos method, started from the ordered state, contains only states with the symmetry of this state.
2.  Matrix product states.  The same pulse is applied to a ring of 16 spins and to the infinite chain, with the same splitting of the time evolution.  As long as the ring is not
    felt, the magnetization and the numbers of bubbles agree.

    python calculations/bubbles_and_mesons/spin_chain/exact_ring.py                5 s
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.spin_chain.chain import State, mesons, strip


def diagonal(L, h):
    """energy of the bonds and of the field h for all configurations"""
    s = 1 - 2 * ((np.arange(2**L)[:, None] >> np.arange(L)) & 1).astype(float)
    return -(s * np.roll(s, 1, axis=1)).sum(1) - h * s.sum(1), s


def flips(v, L):
    """sum of the transverse spin components applied to v"""
    k = np.arange(2**L)
    return sum(v[k ^ (1 << j)] for j in range(L))


def levels(L, g, h, number=6, steps=100):
    """lowest energies with the symmetry of the ordered state, relative to the ground state (Lanczos method)"""
    d, _ = diagonal(L, h)
    k = np.arange(2**L)
    turned = [(k << j | k >> (L - j)) & 2**L - 1 for j in range(L)]                 # the ring turned by j sites
    v, basis, a, b = np.zeros(2**L), [], [], []
    v[0] = 1.0                                                                      # all spins along the field
    for _ in range(steps):
        basis.append(v)
        w = d * v - g * flips(v, L)
        a.append(v @ w)
        for u in basis + basis:
            w -= (u @ w) * u
        w = sum(w[x] for x in turned) / L                                           # keeps rounding errors out of the other momenta
        b.append(np.linalg.norm(w))
        v = w / b[-1]
    e = np.linalg.eigvalsh(np.diag(a) + np.diag(b[:-1], 1) + np.diag(b[:-1], -1))
    return e[1:number + 1] - e[0]


def pulse_on_ring(L, g, h, time, dt):
    """magnetization and probability per site of bubbles with n sites after the pulse g sin^2(pi t/time)"""
    n, t, z, one = round(time / dt), np.array([[0.0, 1.0], [1.0, 0.0]]), np.diag([1.0, -1.0]), np.eye(2)
    psi = np.zeros((2,) * L, complex)                                               # one axis for each spin; index 0: s = +1
    psi[(1,) * L] = 1.0                                                             # all spins against the field
    for k in range(n):
        now = g * np.sin(np.pi * (k + 0.5) / n) ** 2
        H = -np.kron(z, z) - now / 2 * (np.kron(t, one) + np.kron(one, t)) - h / 2 * (np.kron(z, one) + np.kron(one, z))
        e, v = np.linalg.eigh(H)
        for first, tau in ((0, time / n / 2), (1, time / n), (0, time / n / 2)):     # every second bond, as in State.evolve
            U = ((v * np.exp(-1j * tau * e)) @ v.T).reshape(2, 2, 2, 2)
            for j in range(first, L, 2):
                pair = (j, (j + 1) % L)
                psi = np.moveaxis(np.tensordot(U, psi, ((2, 3), pair)), (0, 1), pair)
    psi, s = psi.reshape(-1), diagonal(L, 0.0)[1]
    p, up = np.abs(psi) ** 2, s > 0
    domains = [np.mean([(p * ~up[:, j] * ~up[:, (j + n + 1) % L] * np.all(up[:, (j + 1 + np.arange(n)) % L], axis=1)).sum() for j in range(L)]) for n in range(1, 6)]
    return p @ s.mean(1), np.array(domains)


if __name__ == '__main__':
    g, h = 0.5, 0.25
    eps = 0.48130                                                                   # energy difference of the two vacua; leading order 2 M_0 h = 0.48234
    print('g = %g, h = %g: energies of the mesons' % (g, h))
    for L in (14, 16):
        print('   ring of %d spins                                    %s' % (L, '  '.join('%.4f' % x for x in levels(L, g, h, 5))))
    print('   two walls, matrix elements of the field to first order %s' % '  '.join('%.4f' % x for x in mesons(g, h, eps, number=5)))
    print('   two walls, linear potential                         %s' % '  '.join('%.4f' % x for x in strip(g, eps)[0][:5]))
    L, g, h, time = 16, 0.5, 0.4, 6.0
    m, domains = pulse_on_ring(L, g, h, time, 0.05)
    state = State(100, 1e-13)
    state.evolve(lambda t: g * np.sin(np.pi * t / time) ** 2, lambda t: h, time, 0.05)
    print('\none pulse, g = %g, h = %g, length %g:  magnetization and probability of bubbles with 1 ... 5 sites' % (g, h, time))
    print('   ring of %d spins   %.6f   %s' % (L, m, '  '.join('%.3e' % x for x in domains)))
    print('   infinite chain    %.6f   %s' % (state.order_parameter(), '  '.join('%.3e' % x for x in state.domains(5)[1:])))
    print('   largest difference %.1e' % max(abs(m - state.order_parameter()), *np.abs(domains - state.domains(5)[1:])))
