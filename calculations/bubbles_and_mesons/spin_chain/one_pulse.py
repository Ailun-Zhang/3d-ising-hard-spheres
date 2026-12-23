"""Simulated experiment: the distances of two bubbles from pictures of the spins after one pulse.

All spins start against the field h = 0.35.  The transverse field g(t) = 0.5 sin^2(pi t/18) creates bubbles, and when it vanishes again, their walls come to rest.  A picture then shows
two neighboring bubbles with n sites of false vacuum between them.  The number n labels the meson, and the outer extent of the pair minus the mean size of a bubble is the distance r_n.
The program takes 5000 pictures of 50 spins from the exact state of the infinite chain and compares r_n with the energies of the mesons divided by the energy difference of the vacua.

    python calculations/bubbles_and_mesons/spin_chain/one_pulse.py                 2 s
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.bubbles_and_mesons.spin_chain.chain import State, magnetization, strip

G, H, TIME, SITES, NUMBER, SMALLEST = 0.5, 0.35, 18.0, 50, 5000, 3


def pictures(state, sites, number, random):
    """independent measurements of all spins; 0: true vacuum, 1: false vacuum"""
    out, weight = np.zeros((number, sites), np.int8), state.S[0] ** 2
    left = np.eye(len(weight), dtype=complex)[random.choice(len(weight), size=number, p=weight / weight.sum())]          # state of the chain to the left of the window
    for j in range(sites):
        both = np.einsum('na,asb->nsb', left, state.B[j % 2], optimize=True)
        p = np.sum(np.abs(both) ** 2, axis=2)
        out[:, j] = random.random(number) * p.sum(1) > p[:, 0]
        left = both[np.arange(number), out[:, j]]
        left /= np.linalg.norm(left, axis=1)[:, None]
    return out


def statistics(images):
    """sizes of all bubbles, and outer extents of neighboring bubbles for each number of sites between them"""
    sizes, pairs = [], {n: [] for n in range(1, 7)}
    for row in images:
        d = np.flatnonzero(np.diff(np.concatenate([[1], row, [1]]))).reshape(-1, 2)         # first site of each bubble and first site behind it
        whole = (d[:, 1] - d[:, 0] >= SMALLEST) & (d[:, 0] > 0) & (d[:, 1] < len(row))
        sizes += list((d[:, 1] - d[:, 0])[whole])
        for i in range(len(d) - 1):
            n = d[i + 1, 0] - d[i, 1]
            if whole[i] and whole[i + 1] and n in pairs:
                pairs[n].append(d[i + 1, 1] - d[i, 0])
    return np.array(sizes), {n: np.array(x) for n, x in pairs.items()}


if __name__ == '__main__':
    state = State(200, 1e-11)
    state.evolve(lambda t: G * np.sin(np.pi * t / TIME) ** 2, lambda t: H, TIME, 0.05)
    sizes, pairs = statistics(pictures(state, SITES, NUMBER, np.random.default_rng(5)))
    size, error = sizes.mean(), sizes.std() / np.sqrt(len(sizes))
    eps = 2 * H * magnetization(G) * (1 - 0.0045)                                   # term h^3 of the energy difference
    E = strip(G, eps, size=120)[0]
    print('%d pictures of %d spins:  %d bubbles, mean size %.2f(%d) sites' % (NUMBER, SITES, len(sizes), size, round(100 * error)))
    print(' n   pairs   distance r_n    E_n/eps    bubbles of the same size at random positions')
    for n, x in pairs.items():
        print('%2d    %3d    %5.2f(%d)      %5.2f      %5.2f' % (n, len(x), x.mean() - size, round(100 * np.hypot(x.std() / np.sqrt(len(x)), error)), E[n - 1] / eps, size + n))
