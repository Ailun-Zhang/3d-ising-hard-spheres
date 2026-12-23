"""Ising chain in a transverse and a longitudinal field, H = -sum Z Z - g sum X - h sum Z, periodic: states with zero momentum, even under reflection.

Close to g = 1 the chain is the two-dimensional Ising field theory.  Scaled variables with the exact normalization of the lattice:

    t = g^(1/2) - g^(-1/2),      h_scaled = h [g^(1/2) (1 + g)]^(1/8)/(2 g^(1/2) 1.357838),

and for t > 0 the Yang-Lee edge lies at h_scaled = 0.18930 i t^(15/8).
"""
import numpy as np

SB, EDGE = 1.357838341706595, 0.18930


def operators(L):
    """H at g = h = 0 (diagonal), X, Z (diagonal)"""
    s, mask, rep = np.arange(1 << L), (1 << L) - 1, np.arange(1 << L)
    mirror = sum(((s >> j) & 1) << (L - 1 - j) for j in range(L))
    for r in (s, mirror):
        for _ in range(L):
            rep = np.minimum(rep, r)
            r = ((r << 1) & mask) | (r >> (L - 1))
    states, index, count = np.unique(rep, return_inverse=True, return_counts=True)
    X = np.zeros((len(states),) * 2)
    for j in range(L):
        t = index[states ^ (1 << j)]
        np.add.at(X, (t, np.arange(len(states))), np.sqrt(count / count[t]))
    kinks = states ^ (((states << 1) & mask) | (states >> (L - 1)))
    bits = lambda x: sum((x >> j) & 1 for j in range(L))
    return np.diag(2. * bits(kinks) - L), X, 2. * bits(states) - L


def transverse_field(t):
    s = t / 2 + np.sqrt(1 + t * t / 4 + 0j)
    return s * s


def scaled_field(h, g):
    s = np.sqrt(g + 0j)
    return h * (s * (1 + g))**0.125 / (2 * s * SB)
