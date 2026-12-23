"""Ising chain in a transverse and a longitudinal field: domain walls, pairs of walls, and matrix product states of the infinite chain.

    H = - sum_j (s_j s_(j+1) + g t_j + h s_j),        s, t: Pauli matrices, s the order parameter, units J = hbar = 1

At h = 0 the walls between the two ordered states are free fermions with the energy omega(p).  A field makes one of the two vacua false; the energies per site of the two vacua
differ by eps = 2 M_0 h + O(h^3).  Two walls with false vacuum between them have the energy

    E = omega(p_1) + omega(p_2) + eps w,        w = 1, 2, ...: number of sites between them,

and their wave function vanishes at w = 0.  In the true vacuum this pair is a meson.  Programs of this folder import this module; it prints nothing.
"""
import os
import sys
from pathlib import Path

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
UP, DOWN = 0, 1                                                                     # true and false vacuum: s = +1, -1


# ---------------------------------------------------------------------------------------------------------------------- walls
def omega(p, g):
    """energy of a wall with momentum p"""
    return 2 * np.sqrt(1 + g * g - 2 * g * np.cos(p))


def magnetization(g):
    return (1 - g * g) ** 0.125


def mean_energy(g):
    """average of omega over all momenta"""
    return omega(2 * np.pi * np.arange(4096) / 4096, g).mean()


def strip(g, eps, P=0.0, size=300, inside_true=False):
    """energies and wave functions (columns, w = 1 ... size) of two walls with total momentum P and false vacuum between them; with inside_true a bubble of true vacuum instead"""
    q = 2 * np.pi * np.arange(8192) / 8192
    hop, w = np.fft.ifft(omega(P / 2 + q, g) + omega(P / 2 - q, g)).real, np.arange(1, size + 1)
    H = hop[np.abs(w[:, None] - w[None, :])] - hop[w[:, None] + w[None, :]]         # odd functions of w
    return np.linalg.eigh(H + np.diag((-eps if inside_true else eps) * w))


def field_matrix(g, P=0.0, size=60, points=1024):
    """matrix elements of the field between pairs of walls in units h M_0, beyond the linear potential: exact form factors of the order parameter, first order in h"""
    p, q = 2 * np.pi * (np.arange(points) + 0.5) / points, 2 * np.pi * np.arange(points) / points
    p1, p2, q1, q2 = omega(P / 2 + p, g), omega(P / 2 - p, g), omega(P / 2 + q, g), omega(P / 2 - q, g)
    kernel = (p1[:, None] + q1[None, :]) * (p2[:, None] + q2[None, :]) / (4 * np.sqrt(p1[:, None] * q1[None, :] * p2[:, None] * q2[None, :])) - 1
    kernel = -kernel / np.sin((p[:, None] - q[None, :]) / 2) ** 2
    if P > 1e-9:
        leg = lambda x, a, b: (a - b) / (2 * np.sin(P / 2) * np.sqrt(a * b))
    else:
        leg = lambda x, a, b: 4 * g * np.sin(x) / a**2                              # derivative of omega divided by omega
    w = np.arange(1, size + 1)
    left, right = np.exp(1j * np.outer(w, p)) / points, np.exp(-1j * np.outer(q, w)) / points
    a, b = left @ leg(p, p1, p2), leg(q, q1, q2) @ right
    V = (left @ kernel @ right - left @ kernel @ right.conj()).real - 0.5 * np.outer(a, b - b.conj()).real
    return (V + V.T) / 2


def mesons(g, h, eps, P=0.0, number=6, size=300):
    """energies E_n(P) of the mesons with the matrix elements of the field to first order in h"""
    q = 2 * np.pi * np.arange(8192) / 8192
    hop, w = np.fft.ifft(omega(P / 2 + q, g) + omega(P / 2 - q, g)).real, np.arange(1, size + 1)
    H = hop[np.abs(w[:, None] - w[None, :])] - hop[w[:, None] + w[None, :]] + np.diag(eps * w)
    V = field_matrix(g, P)
    H[:len(V), :len(V)] += h * magnetization(g) * V
    return np.linalg.eigvalsh(H)[:number]


# ----------------------------------------------------------------------------------------------------- matrix product states
def gate(g, h, tau):
    """exp(-i tau H) for two neighboring spins; imaginary tau for a projection onto the ground state"""
    s, t, one = np.diag([1.0, -1.0]), np.array([[0.0, 1.0], [1.0, 0.0]]), np.eye(2)
    H = -np.kron(s, s) - g / 2 * (np.kron(t, one) + np.kron(one, t)) - h / 2 * (np.kron(s, one) + np.kron(one, s))
    e, v = np.linalg.eigh(H)
    return ((v * np.exp(-1j * tau * e)) @ v.T).reshape(2, 2, 2, 2)


class State:
    """infinite chain with a unit cell of two sites, right-canonical tensors B[i] (left, spin, right) and Schmidt values S[i] on the bond to the left of site i"""

    def __init__(self, bond=128, cut=1e-12, spin=DOWN):
        tensor = np.zeros((1, 2, 1), complex)
        tensor[0, spin, 0] = 1
        self.B, self.S, self.bond, self.cut, self.lost = [tensor, tensor.copy()], [np.ones(1), np.ones(1)], bond, cut, 0.0

    def update(self, i, U):
        """applies a gate to the sites i and i + 1; Schmidt values are never divided by (M. B. Hastings, J. Math. Phys. 50, 095207 (2009))"""
        j = 1 - i
        C = np.tensordot(self.B[i], self.B[j], (2, 0))
        C = np.tensordot(U, C, ((2, 3), (1, 2))).transpose(2, 0, 1, 3)
        left, right = C.shape[0], C.shape[3]
        theta = (self.S[i][:, None] * C.reshape(left, -1)).reshape(2 * left, 2 * right)
        try:
            _, S, v = sl.svd(theta, full_matrices=False, check_finite=False)
        except np.linalg.LinAlgError:
            _, S, v = sl.svd(theta, full_matrices=False, check_finite=False, lapack_driver='gesvd')
        weight = S**2
        total = weight.sum()
        keep = max(1, min(self.bond, int(np.sum(weight > self.cut * total))))
        self.lost += 1 - weight[:keep].sum() / total
        self.S[j] = S[:keep] / np.sqrt(weight[:keep].sum())
        self.B[j] = v[:keep].reshape(keep, 2, right)
        self.B[i] = np.tensordot(C, self.B[j].conj(), ((2, 3), (1, 2))) / np.sqrt(total)

    def evolve(self, g, h, time, dt, report=None, every=0):
        """fields g(t) and h(t) as functions; second-order splitting with the fields in the middle of each step.  report(state, t) is called after every `every` steps"""
        n = round(time / dt)
        dt = time / n
        field = lambda k: (g((k + 0.5) * dt), h((k + 0.5) * dt))
        half = gate(*field(0), dt / 2)
        self.update(0, half)
        for k in range(n):
            self.update(1, gate(*field(k), dt))
            closing, here = gate(*field(k), dt / 2), every and (k + 1) % every == 0
            if here or k == n - 1:
                self.update(0, closing)
                if here and report:
                    report(self, (k + 1) * dt)
                if k < n - 1:
                    self.update(0, gate(*field(k + 1), dt / 2))
            else:                                                                   # the half steps of neighboring steps together
                opening = gate(*field(k + 1), dt / 2)
                self.update(0, (opening.reshape(4, 4) @ closing.reshape(4, 4)).reshape(2, 2, 2, 2))

    def project(self, g, h, steps=(200, 400, 600, 1500, 60)):
        """ground state by evolution in imaginary time with decreasing time steps"""
        for tau, n in zip((0.1, 0.02, 0.005, 0.001, 0.0), steps):
            a, b = gate(g, h, -0.5j * tau), gate(g, h, -1j * tau)
            for _ in range(n):
                self.update(0, a)
                self.update(1, b)
                self.update(0, a)
        return self

    def order_parameter(self):
        """mean of s"""
        out = 0
        for B, S in zip(self.B, self.S):
            weight = np.einsum('lar->a', np.abs(S[:, None, None] * B) ** 2)
            out += (weight[UP] - weight[DOWN]) / weight.sum() / 2
        return out

    def energy(self, g, h):
        """per site"""
        s, t, one, out = np.diag([1.0, -1.0]), np.array([[0.0, 1.0], [1.0, 0.0]]), np.eye(2), 0
        H = (-np.kron(s, s) - g / 2 * (np.kron(t, one) + np.kron(one, t)) - h / 2 * (np.kron(s, one) + np.kron(one, s))).reshape(2, 2, 2, 2)
        for i in (0, 1):
            x = np.tensordot(self.S[i][:, None, None] * self.B[i], self.B[1 - i], (2, 0))
            out += np.einsum('labr,abcd,lcdr->', x.conj(), H, x, optimize=True).real / np.sum(np.abs(x) ** 2) / 2
        return out

    def domains(self, size=60):
        """probability per site of a domain of s = +1 with n = 1 ... size sites"""
        P = np.zeros(size + 1)
        for i in (0, 1):
            x, k = self.S[i][:, None] * self.B[i][:, DOWN, :], 1 - i
            for n in range(1, size + 1):
                x, k = x @ self.B[k][:, UP, :], 1 - k
                P[n] += np.sum(np.abs(x @ self.B[k][:, DOWN, :]) ** 2) / 2
        return P

    def without_field(self, g, time=12.0, dt=0.05):
        """switches the field h off at once and the transverse field slowly.  The fluctuations of the vacuum disappear, and the walls, now free, keep their momenta.
        Returns the values of the transverse field during the steps, for the calculation of the free motion"""
        def ramp(t):
            y = min(max(t / time, 0.0), 1.0) ** 1.67
            return g * (1 - 3 * y**2 + 2 * y**3)
        n = round(time / dt)
        self.evolve(ramp, lambda t: 0.0, time, dt)
        return np.array([ramp((k + 0.5) * time / n) for k in range(n)]), time / n

    def amplitudes(self, size=100, gap=100, single=150):
        """amplitudes of one bubble with n sites, and of two bubbles with s1 and s2 sites and w sites between them, divided by that of the false vacuum; also the
        probability of the false vacuum per site"""
        up, down = [B[:, UP, :] for B in self.B], [B[:, DOWN, :] for B in self.B]
        values, right = np.linalg.eig(down[0] @ down[1])
        k = np.argmax(np.abs(values))
        other, left = np.linalg.eig((down[0] @ down[1]).T)
        per_site, r0, l0 = np.sqrt(values[k]), right[:, k], left[:, np.argmin(np.abs(other - values[k]))]
        r, l, norm = [r0, down[1] @ r0 / per_site], [l0, l0 @ down[0] / per_site], l0 @ r0
        tail = [[r[0]], [r[1]]]                                                     # tail[b][s]: s sites of true vacuum from site b on, then false vacuum
        for s in range(1, size + 1):
            tail[0].append(up[0] @ tail[1][s - 1] / per_site)
            tail[1].append(up[1] @ tail[0][s - 1] / per_site)
        tail = [np.array(x[1:]) for x in tail]
        one, two = np.zeros(single + 1, complex), np.zeros((size + 1, gap + 1, size + 1), complex)
        for b in (0, 1):
            v, k = l[b], b
            for s in range(1, max(single, size) + 1):
                v, k = v @ up[k] / per_site, 1 - k
                if s <= single:
                    one[s] += (v @ r[k]) / norm / 2
                if s <= size:
                    u, m = v, k
                    for w in range(1, gap + 1):
                        u, m = u @ down[m] / per_site, 1 - m
                        two[s, w, 1:] += tail[m] @ u / norm / 2
        return one, two, float(abs(values[k]))


def vacuum(g, bond=80):
    """ground state at h = 0 with s < 0"""
    return State(bond, 1e-14).project(g, 0.0)


def switched_on(h, time):
    """field that grows to h within this time"""
    return lambda t: h * np.sin(np.pi * min(t, time) / (2 * time)) ** 2 if time else h


def survival(before, state):
    """logarithm of the probability per site to find the state `before`"""
    x, last = np.ones((before.B[0].shape[0], state.B[0].shape[0]), complex), 0
    for _ in range(400):
        for a, b in zip(before.B, state.B):
            x = np.einsum('ab,asc,bsd->cd', x, a.conj(), b, optimize=True)
        n = np.linalg.norm(x)
        x = x / n
        if abs(n - last) < 1e-14:
            break
        last = n
    return float(np.log(n))
