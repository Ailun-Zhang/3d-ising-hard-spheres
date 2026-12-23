"""The gas of critical droplets in the metastable phase: density, contact of two droplets, pressure, critical points.

d = 3, lengths in units of the correlation length xi:

    w = A/X^2 = (4 pi/3) Sigma R^2                                              barrier; R is the radius of the critical droplet
    z = i C w^(8/3) exp[-w + a1/w + a2/w^2 + l ln(w)/w] / (2R)^3      density of single droplets
    Y = z d_c^3 = i C w^(8/3) e^(-w) ... (d_c/2R)^3                             activity in units of the excluded sphere
    p = z (1 + b_2 Y + b_3 Y^2)                                                 pressure: hard spheres of diameter d_c
    F = -K dp/dX,   K = [A/((4 pi/3) Sigma^3)]^(1/2)                            contribution to M/(B |t|^beta)

Contact distance.  The walls of two droplets attract each other at a distance of order xi.  On the metastable side the excluded distance is complex.
Leading behaviour for large droplets with smooth walls:

    d_c = 2R + ln(12 pi Sigma R) + gamma_E - i pi.

The calculation with rough walls and droplets of finite size (calculations/droplets/contact/excluded_volume.py) is used in the form d_c = 2R + sum_k c_k R^(-k), with the
coefficients of data/numbers.toml, section [contact].  Some constants of this calculation are measured in magnets.

d = 2:  Y = (2 i C/pi^2) w exp(-w + kappa lambda) f(lambda),  lambda = pi/w,  f = (1 + mu)^2 exp[C_v v/(1 + mu)^2]: contact of fluctuating walls.
"""
import json

import mpmath as mp
from mpmath import mpc, mpf

from .inputs import DATA, NUMBERS

_in = NUMBERS


def num(x):
    """float of the input file -> mpf with exactly the printed digits"""
    return mpf(repr(x)) if isinstance(x, float) else mpf(x)


SHAPES = {                                                                        # a1, a2, coefficient of ln(w)/w
    'theory': (num(_in['droplet_density']['a1'][0]), mpf(0), mpf(-1) / 3),
    'theory, a1 + 2': (num(_in['droplet_density']['a1'][0]) + 2, mpf(0), mpf(-1) / 3),
    'theory, a1 - 2': (num(_in['droplet_density']['a1'][0]) - 2, mpf(0), mpf(-1) / 3),
    **{'count, fit %d' % (k + 1): (*map(num, f[1:]), mpf(0)) for k, f in enumerate(_in['droplet_density']['fits'])},
}
LN_C = {**{'count, fit %d' % (k + 1): f[0] for k, f in enumerate(_in['droplet_density']['fits'])}, 'theory': float(mp.log(_in['droplet_density']['C'][0]))}        # ln C that belongs to each shape


class Gas3D:
    B2, B3 = -2 * mp.pi / 3, mpf('7.4022')

    def __init__(self, C=1, shape='theory', contact='full', Sigma=None, Yc=None, ln_volume=0):
        """contact: 'full' (rough walls, finite droplets), 'solved' (smooth walls, droplet of phi^4 theory), 'asymptotic' (large droplets, smooth walls), 'real' (the same without
        -i pi), 'hard' (d_c = 2R);
        ln_volume: added to ln (d_c/2R)^3 (used for its error)"""
        self.B2 = -2 * mp.pi / 3
        self.C = mpf(C)
        self.a1, self.a2, self.log = SHAPES[shape] if isinstance(shape, str) else map(num, shape)
        self.Sigma = num(Sigma or _in['barrier']['Sigma_xi2'][0])
        self.Yc = num(Yc or _in['hard_spheres']['Yc_d3'][0])
        self.contact, self.ln_volume = contact, mpc(ln_volume)
        self.series = [mpc(num(x), num(y)) for x, y in _in['contact']['series']]
        self.correction = []
        if contact == 'solved':
            fit = json.loads((DATA / 'contact' / 'solved_droplet.json').read_text())
            self.correction = [mpc(num(x), num(y)) for x, y in zip(fit['re'], fit['im'])]            # delta = sum_k c_k R^(-k)

    def radius(self, w):
        return mp.sqrt(3 * w / (4 * mp.pi * self.Sigma))

    def distance(self, R):
        """d_c and R dd_c/dR"""
        if self.contact == 'hard':
            return 2 * R, 2 * R
        if self.contact == 'full':
            terms = [c * R**(-k) for k, c in enumerate(self.series)]
            return 2 * R + mp.fsum(terms), 2 * R - mp.fsum(k * v for k, v in enumerate(terms))
        d, slope = 2 * R + mp.log(12 * mp.pi * self.Sigma * R) + mp.euler - (0 if self.contact == 'real' else 1j * mp.pi), 2 * R + 1
        for k, c in enumerate(self.correction):
            d += c * R**(-k)
            slope -= k * c * R**(-k)
        return d, slope

    def volume(self, w):
        """(d_c/2R)^3"""
        R = self.radius(mpc(w))
        return (self.distance(R)[0] / (2 * R))**3

    def parts(self, w):
        """ln z, d ln z/d ln w, ln d_c^3, d ln d_c^3/d ln w"""
        R, L = self.radius(w), mp.log(w)
        ln_z = mp.log(self.C) + 0.5j * mp.pi + mpf(8) / 3 * L - w - 3 * mp.log(2 * R) + self.a1 / w + self.a2 / w**2 + self.log * L / w
        slope_z = mpf(7) / 6 - w - self.a1 / w - 2 * self.a2 / w**2 + self.log * (1 - L) / w
        d, slope = self.distance(R)
        return ln_z, slope_z, 3 * mp.log(d) + self.ln_volume, 3 * slope / (2 * d)

    def ln_activity(self, w):
        ln_z, _, ln_volume, _ = self.parts(w)
        return ln_z + ln_volume

    def edge(self, Delta):
        """The Yang-Lee edge lies at arg w = 2 pi (Delta - 3/2).  Y = Y_c there: the phase fixes |w|, the modulus the density.  Returns |w|, ln C (for self.C = 1)."""
        phase = 2 * mp.pi * (Delta - mpf(3) / 2)

        def missing(r):
            return mp.im(self.ln_activity(r * mp.expj(phase))) + mp.pi
        start = mp.pi * mpf('1.62') / mp.sin(phase)
        r = mp.findroot(missing, (start, start * 1.02), tol=mpf(10)**(-20))
        return r, mp.log(-self.Yc) - mp.re(self.ln_activity(r * mp.expj(phase)))

    def critical_point(self, guess=mpc(12, 5), n=1):
        """solves Y(w) = Y_c, arg Y = -(2n-1) pi, for given density; returns Delta = 3/2 + arg(w)/2 pi (n = 1) and w"""
        w = mp.findroot(lambda w: self.ln_activity(w) - mp.log(-self.Yc) + 1j * mp.pi * (2 * n - 1), guess, tol=mpf(10)**(-20))
        return mpf(3) / 2 + mp.arg(w) / (2 * mp.pi), w

    def bind(self, A):
        """fixes the barrier w = A/X^2 (units of linear_system.py) and returns the function F(X)"""
        A = mpf(A)
        K = mp.sqrt(A / (4 * mp.pi / 3 * self.Sigma**3))

        def F(X):
            w = A / X**2
            if w.real > 400:
                return mpc(0)
            ln_z, s, ln_volume, v = self.parts(w)
            z = mp.exp(ln_z)
            Y = z * mp.exp(ln_volume)
            return 2 * K / X * z * (s + self.B2 * Y * (2 * s + v) + self.B3 * Y * Y * (3 * s + 2 * v))
        return F


def single_droplets(A, d=3):
    """leading law with a free amplitude: Im of the free energy ~ X^b exp(-A/X^(d-1)), b = -7/3 (d = 3), 1 (d = 2)"""
    A, b, m = mpf(A), mpf(-7) / 3 if d == 3 else mpf(1), d - 1

    def F(X):
        if (A / X**m).real > 400:
            return mpc(0)
        return -2j * mp.exp(-A / X**m) * (b * X**(b - 1) + m * A * X**(b - 1 - m))
    return F


class Gas2D:
    def __init__(self, C=1, c1=0, walls=True, terms=3):
        """C: density in units of the exact one; c1: added to kappa; walls=False: hard disks; terms: number of virial terms"""
        p = _in['ising2d']
        self.C, self.walls, self.terms = mpf(C), walls, terms
        self.kappa, self.mu1, self.mu3, self.v3, self.Cv = num(p['kappa']) + mpf(c1), *(num(p[k]) for k in ('mu1', 'mu3', 'v3', 'Cv'))
        self.Yc = num(_in['hard_spheres']['Yc_d2'][0])
        b2 = mp.pi / 2
        b3 = b2**2 * (mpf(4) / 3 - mp.sqrt(3) / mp.pi)
        self.b = [mpf(1), -b2, 2 * b2**2 - b3 / 2][:terms]

    def factor(self, w):
        """f(lambda) and its logarithmic derivative with respect to X (lambda ~ X)"""
        if not self.walls:
            return mpf(1), mpf(0)
        t = mp.exp(mp.log(mp.pi / w) / 3)
        u, du = 1 + self.mu1 * t**2 + self.mu3 * t**4, (2 * self.mu1 * t**2 + 4 * self.mu3 * t**4) / 3
        v = self.v3 * t**4
        return u**2 * mp.exp(self.Cv * v / u**2), 2 * du / u + self.Cv * (mpf(4) / 3 * v / u**2 - 2 * v * du / u**3)

    def volume(self, w):
        """(d_c/2R)^2 = f"""
        return self.factor(mpc(w))[0]

    def ln_weight(self, w):
        """ln Y without the factor f"""
        return mp.log(self.C * 2 / mp.pi**2) + 0.5j * mp.pi + mp.log(w) - w + (self.kappa if self.walls else 0) * mp.pi / w

    def ln_activity(self, w):
        return self.ln_weight(w) + mp.log(self.factor(w)[0])

    def edge(self, Delta):
        """as Gas3D.edge, with arg w = pi (Delta - 3/2)"""
        phase = mp.pi * (Delta - mpf(3) / 2)
        r = mp.findroot(lambda r: mp.im(self.ln_activity(r * mp.expj(phase))) + mp.pi, (mpf(6), mpf('6.5')), tol=mpf(10)**(-20))
        return r, mp.log(-self.Yc) - mp.re(self.ln_activity(r * mp.expj(phase)))

    def critical_point(self, n=1):
        """n-th solution of Y(w) = Y_c, arg Y = -(2n-1) pi; returns Delta = 3/2 + arg(w)/pi (meaningful for n = 1) and w"""
        guess = mpc(2.2 + 0.8 * float(mp.log(n)), 5.9 + 6.28 * (n - 1))
        w = mp.findroot(lambda w: self.ln_activity(w) - mp.log(-self.Yc) + 1j * mp.pi * (2 * n - 1), guess, tol=mpf(10)**(-20))
        return mpf(3) / 2 + mp.arg(w) / mp.pi, w

    def bind(self, A=None):
        A = num(_in['ising2d']['barrier']) if A is None else mpf(A)

        def F(X):
            w = A / X
            if w.real > 170:
                return mpc(0)
            f, df = self.factor(w)
            Y, s = mp.exp(self.ln_weight(w)), -1 + w + (self.kappa if self.walls else 0) * mp.pi / w
            return -mp.pi * X / (2 * A) * mp.fsum(b * Y**(k + 1) * f**k * (2 + (k + 1) * s + k * df) for k, b in enumerate(self.b))
        return F
