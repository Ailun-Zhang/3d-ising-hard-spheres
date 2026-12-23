"""A solution of linear_system.py as a function: magnetization, scaling function, and the universal ratios that need the whole function.

Units: M(0, h) = h^(1/delta) and M(t < 0, h -> 0+) = (-t)^beta, reached with t = c rho (1 - theta^2), c = B^(1/beta).
"""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar


class EquationOfState:
    def __init__(self, system, solution):
        s2, r = system.measure(solution)
        self.s2, self.r = np.array([complex(v) for v in s2]), np.array([complex(v) for v in r])
        self.beta, self.Delta = float(system.beta), float(system.g.Delta)
        self.c = solution['B']**(1 / self.beta)
        self.system, self.solution = system, solution

    def m(self, theta):
        """m(theta) for real or complex theta (scalar or array) off the cuts"""
        theta = np.asarray(theta)
        value = 2 * theta / np.pi * (self.r / (self.s2 + theta[..., None]**2)).sum(-1)
        if not np.iscomplexobj(theta):
            return value.real
        near = abs(theta**2 * (2 * self.Delta - 1) + 1) < 0.6                       # neighborhood of the Yang-Lee edge: other nodes, see System.measure
        if near.any():
            if not hasattr(self, 'near'):
                self.near = [np.array([complex(v) for v in q]) for q in self.system.measure(self.solution, arc=False)]
            s2, r = self.near
            value = np.where(near, 2 * theta / np.pi * (r / (s2 + theta[..., None]**2)).sum(-1), value)
        return value

    def theta(self, z):
        """solves z = t h^(-1/Delta) = c (1 - theta^2) theta^(-1/Delta)"""
        z = np.asarray(z, float)
        lo, hi = np.full(z.shape, -40.), np.full(z.shape, 40.)
        for _ in range(200):
            mid = (lo + hi) / 2
            up = self.c * (1 - np.exp(2 * mid)) * np.exp(-mid / self.Delta) > z
            lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
        return np.exp((lo + hi) / 2)

    def f(self, z):
        """scaling function f(z) = M h^(-1/delta)"""
        q = self.theta(z)
        return self.m(q) * q**(-self.beta / self.Delta)

    def slope(self, theta):
        """dm/dtheta for real theta"""
        q = np.asarray(theta, float)[..., None]**2
        return 2 / np.pi * (self.r * (self.s2 - q) / (self.s2 + q)**2).sum(-1).real

    def f_chi(self, z):
        """h^(1-1/delta) dM/dh as a function of z"""
        q = self.theta(z)
        numerator = (1 - q**2) * self.slope(q) + 2 * self.beta * q * self.m(q)
        return numerator / (1 + (2 * self.Delta - 1) * q**2) * q**(1 - self.beta / self.Delta)

    def susceptibility_maximum(self):
        """max over t of chi(t, h) at fixed h, divided by chi(0, h), and its position z"""
        s = minimize_scalar(lambda z: -float(self.f_chi(z)), bracket=(1.7, 2.0, 2.3), tol=1e-7)
        return -s.fun * self.Delta / self.beta, s.x

    def free_energy(self):
        """amplitudes of |t|^(beta + Delta) in the free energy F, dF/dh = M, at h = 0 for t > 0 and t < 0 (units c = m(1) = 1, common sign reversed).
        With F = rho^p g(theta), p = beta + Delta, they are the finite parts of int [1 + (2 Delta - 1) theta^2] m(theta) |1 - theta^2|^(-p-1) dtheta on both sides of theta = 1"""
        p, k = self.beta + self.Delta, 2 * self.Delta - 1

        def phi(u):                                                                 # integrand without the singular factor, u = 1 - theta^2
            q = np.sqrt(1 - u + (0j if np.iscomplexobj(u) else 0))
            return (1 + k * (1 - u)) * self.m(q) / (2 * q)
        circle = 0.4 * np.exp(2j * np.pi * np.arange(128) / 128)
        T = [np.mean(phi(circle) / circle**n).real for n in range(26)]

        def rest(u):
            return float(phi(u)) - T[0] - T[1] * u - T[2] * u * u if abs(u) > 0.1 else sum(T[n] * u**n for n in range(3, 26))
        plus = quad(lambda u: rest(u) * u**(-p - 1), 0, 1 - 1e-13, limit=400, points=(0.1,), epsabs=1e-9, epsrel=1e-9)[0] + sum(T[n] / (n - p) for n in range(3))
        minus = quad(lambda u: rest(-u) * u**(-p - 1), 0, 1, limit=400, points=(0.1,), epsabs=1e-9, epsrel=1e-9)[0] + sum(T[n] * (-1)**n / (n - p) for n in range(3))
        minus += quad(lambda x: float(phi(-np.exp(x))) * np.exp(-p * x), 0, 60, limit=400, epsabs=1e-9, epsrel=1e-9)[0]
        return plus, minus

    def specific_heat_ratio(self):
        """A+/A-"""
        plus, minus = self.free_energy()
        return plus / minus

    def further_ratios(self):
        """r6 = 10 - C6+ C+/(C4+)^2;  Rc = alpha A+ C+/B^2;  q1, q2: f(z) = 1 + q1 z + q2 z^2 + ...;  z_hat = |z_c| Rchi^(-1/gamma)"""
        s, D, p = self.solution, self.Delta, self.beta + self.Delta
        a = [(2 / np.pi * (-1)**k * (self.r / self.s2**(k + 1)).sum()).real for k in range(3)]                 # m = a0 theta + a1 theta^3 + a2 theta^5
        b = np.array([a[0], a[1] + self.beta * a[0], a[2] + self.beta * a[1] + self.beta * (self.beta + 1) / 2 * a[0]])      # M/t^beta in powers of theta
        # theta in powers of x = h/t^Delta = theta (1 - theta^2)^(-Delta)
        t3, t5 = -D, 3 * D * D - D * (D + 1) / 2
        C2, C4, C6 = b[0], 6 * (b[1] + b[0] * t3), 120 * (b[2] + 3 * b[1] * t3 + b[0] * t5)
        z = np.cos(np.pi * (np.arange(24) + 0.5) / 24) / 2
        q = np.polynomial.Polynomial.fit(z, self.f(z), 12).convert().coef
        plus, _ = self.free_energy()
        return dict(r6=10 - C6 * C2 / C4**2, Rc=-(2 - p) * p * (p - 1) * plus * s['Cp'] / s['B']**2, q1=q[1], q2=q[2], z_hat=self.edge_position() * s['Rchi']**(-1 / (D - self.beta)))

    def edge_position(self):
        """|z_c|: position of the Yang-Lee edge in the variable z = t h^(-1/Delta), units f(0) = 1, f -> (-z)^beta"""
        s2 = 1 / (2 * self.Delta - 1)
        return self.c * (1 + s2) * s2**(-0.5 / self.Delta)

    def ratios(self):
        s = self.solution
        peak, z = self.susceptibility_maximum()
        return dict(U2=s['U2'], Rchi=s['Rchi'], chi_max=peak, z_max=z, v3=s['v3'], R4m=s['R4m'], R4p=s['R4p'], A_ratio=self.specific_heat_ratio(), z_edge=self.edge_position(), **self.further_ratios())
