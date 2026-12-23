"""Errors of the exponents: every input of the direct solution is changed by its error, and the solution follows from the derivatives of the four equations.

Sources, in the order of the output

    number of droplets       the last calculated order of the loop expansion is left out, as a function of the barrier: the third loop in d = 3, the second one in the other dimensions (d = 2, where the leading
                             orders are exact: 0.02 in ln g, and a term -0.6/w^2);  d > 3, where the two-loop order is an estimate: once more the same size for the missing orders
    its phase                imaginary part of ln g at the edge: 0.05 for d = 3, 0.10 above and for d = 3 with two loops, imaginary part of the last calculated order for 2 < d < 3, 0.02 in d = 2
    third loop               d = 3: other forms of T_3(x), which describe the calculated droplets as well and differ at the complex barrier of the edge
    tension                  coupling 14.2 +- 0.4 in d = 3, interpolated in d
    hard spheres             critical activity, critical pressure, strength of the singularity
    soft contact             factors c_R, c_Q of the two ratios at the edge
    measured contact         the same factors, and the contact distance in the gas law, with constants measured in magnets instead of those of phi^4 theory (inputs.py); d > 2
    exponents of the edge    sigma +- 0.0006 between the known dimensions; next power +- 0.05
    gas on the way           contact volume in the gas law: 10 %, 0.1 rad (d > 3: 20 %, 0.25 rad), or such that Y = Y_c at the edge;  order of the gas law 2, 4, 5 instead of 3
    gradual switching        the higher orders of the gas law are switched on gradually away from the metastable direction (class SwitchedGas), with the index p = |w_e|, |w_e| +- 2
    quadrature               order of the Taylor polynomial
    least squares            other weights of the four equations

Of several changes for one source the largest counts.  The sources are added in quadrature.  The total contains also half the spread between the orders J (direct.py).

    python calculations/exponents/errors.py           1 s: the table from the stored changes (data/exponents/errors.json)
    python calculations/exponents/errors.py 2         30 s: the changes in d = 2 again;  other dimensions: 2 min each;  "3, two loops": the weight of a droplet to two loops;  written to build/exponents/errors.json
"""
import json
import sys
from pathlib import Path

import numpy as np
from mpmath import mp, mpc

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.exponents.direct import CENTRAL, bracket, result, select, single_orders, stored
from calculations.exponents.inputs import DIMENSIONS, THIRD, contact, highest, make_gas, soft_contact, spheres, values
from calculations.exponents.solve import WEIGHTS, Gas, Solver, arithmetic, ball, exact, field_unit
from critical_droplets.solver.inputs import DATA, low_priority, output

PHASE = {2: 0.02, 3: 0.05, 3.25: 0.10, 3.5: 0.10}
SOFT = {2: (0.005, 0.005, 0.005, 0.005), 2.25: (0.008, 0.01, 0.015, 0.015), 2.5: (0.009, 0.01, 0.02, 0.015), 2.75: (0.01, 0.01, 0.027, 0.015), 3: (0.01, 0.005, 0.03, 0.011),
        3.25: (0.02, 0.02, 0.04, 0.03), 3.5: (0.02, 0.02, 0.04, 0.03)}         # |c_R|, arg c_R, |c_Q|, arg c_Q
SIGMA = {2: 0., 2.25: 0.0006, 2.5: 0.0006, 2.75: 0.0006, 3: 0.0005, 3.25: 0.0006, 3.5: 0.0006}


class SwitchedGas(Gas):
    """Gas law whose second and third order are switched on gradually off the metastable direction (Stokes phenomenon).  The series in 1/w of a single droplet diverges, and its terms beyond the order p
    add up to a contribution of two and three droplets with the weight

        u(w) = (i/pi) e^(-i pi p) Gamma(p) Gamma(1-p, -w),        Im w > 0,

    which falls from one in the metastable direction (p = w) to zero away from it.  With the analytic continuations v_r + i v_i = v of the real and the imaginary part of the contact volume

        Phi = g + b_2 g^2 (v - u v_r) + g^3 [b_3 v^2 - 2 u b_2^2 v v_r + 2i u_2 (b_2^2 - b_3) v_r v_i],        u_2 = u for 2w and 2p."""

    def __init__(self, index, *arguments):
        super().__init__(*arguments)
        self.index, self.conjugate = index, contact(arguments[0], conjugate=True)

    @staticmethod
    def remainder(w, p):
        """u and du/d ln w = (i/pi) Gamma(p) w^(1-p) e^w"""
        if isinstance(w, mpc):
            p = exact(p + (1e-9 if abs(p - round(p)) < 1e-10 else 0))
            c = mp.gamma(p) * mpc(0, 1) / mp.pi
            return c * mp.expj(-mp.pi * p) * mp.gammainc(1 - p, -w), c * mp.exp((1 - p) * mp.log(w) + w)
        # double precision: u = -(i/pi) w^(1-p) e^w int_0^infinity e^(-s) s^(p-1)/(s-w) ds on the ray s = t e^(-0.35 i), scaled by the maximum of the integrand
        w = np.atleast_1d(np.asarray(w, complex))
        x, near = np.linspace(-6., 6., 481), w.real < 300                       # further away g vanishes
        width = 0.342 * np.sqrt(14 / p)
        s, top, base = p * np.exp(width * x - 0.35j), -p + p * np.log(p), np.where(near, w, 0) + (1 - p) * np.log(w)
        integral = (np.exp(-s + p * np.log(s) - top) * (x[1] - x[0]) * width / (s - w[:, None])).sum(1)
        ln_gamma = float(mp.loggamma(p))
        return -1j / np.pi * np.exp(base + top) * integral * near, 1j / np.pi * np.exp(base + ln_gamma) * near

    def parts(self, w):
        """v_r, v_i, and their derivatives with respect to ln w"""
        ln, exp, number = arithmetic(w)
        e = number(self.d - 1)
        ln_r = (ln(w) - number(self.ln_unit)) / e
        (a, da), (b, db) = self.contact(ln_r), self.conjugate(ln_r)
        a, b = exp(a + number(self.ln_volume)), exp(b + number(self.ln_volume.conjugate()))
        da, db, i = a * da / e, b * db / e, number(2j)
        return (a + b) / 2, (a - b) / i, (da + db) / 2, (da - db) / i

    def magnetization(self, w):
        _, exp, number = arithmetic(w)
        ln_g, slope, ln_v, slope_v = self.logarithms(w)
        g, v, (r, i, dr, di), (u, du), (u2, du2) = exp(ln_g), exp(ln_v), self.parts(w), self.remainder(w, self.index), self.remainder(2 * w, 2 * self.index)
        b2, b3, dv = number(self.b[1]), number(self.b[2]), v * slope_v
        c = number(2j) * (b2 * b2 - b3)
        second, third = v - u * r, b3 * v * v - 2 * b2 * b2 * u * v * r + c * u2 * r * i
        d_second = dv - du * r - u * dr
        d_third = 2 * b3 * v * dv - 2 * b2 * b2 * (du * v * r + u * dv * r + u * v * dr) + c * (du2 * r * i + u2 * dr * i + u2 * r * di)
        Phi = g * (1 + b2 * g * second + g * g * third)
        d_Phi = g * (slope + b2 * g * (2 * slope * second + d_second) + g * g * (3 * slope * third + d_third))
        return -(number(self.d) * Phi - number(self.d - 1) * d_Phi) / (number(field_unit(self.d)) * w)

    def at_edge(self, w, Yc):
        """the factor of g that belongs to the critical point Y = Y_c changes as well: g -> g f,  f = 1 - u b_2 (v_r/v) Y + 2i u_2 (b_2^2 - b_3) (v_r v_i/v^2) Y^2,  Y f = Y_c"""
        w = complex(w)
        ln_g, slope, ln_v, slope_v = map(complex, self.logarithms(w))
        v, (r, i, dr, di) = np.exp(ln_v), map(complex, self.parts(w))
        (u, du), (u2, du2) = (map(complex, self.remainder(mpc(k * w), k * self.index)) for k in (1, 2))
        b2, b3, Y = self.b[1], self.b[2], Yc
        A, C = b2 * r / v, 2j * (b2 * b2 - b3) * r * i / v**2
        for _ in range(60):
            Y = Yc / (1 - u * A * Y + u2 * C * Y * Y)
        f, y = 1 - u * A * Y + u2 * C * Y * Y, slope + slope_v
        dA, dC = A * (dr / r - slope_v), (C * (dr / r + di / i - 2 * slope_v) if abs(i) > 1e-12 * abs(v) else 0.)
        df = (-(du * A + u * dA + u * A * y) * Y + (du2 * C + u2 * dC + 2 * u2 * C * y) * Y * Y) / f
        return ln_g + np.log(f), ln_g + ln_v + np.log(f), -(self.d - 1) * (y + df), -(self.d - 1) * slope_v


def last_order(d, a, w, loops=None):
    """contribution of the last calculated order of the loop expansion to ln g at the barrier w"""
    loops = loops or highest(d)
    return complex(make_gas(d, a, loops=loops).logarithms(complex(w))[0] - make_gas(d, a, loops=loops - 1).logarithms(complex(w))[0]) if d > 2 else 0j


def changes(d, z, c, loops):
    """for every source a list of (changes of the solver, changes of the gas);  z: solution, c: constants of hard spheres"""
    unit, W, w = ball(d) * z['tension'], z['W'], z['w']                         # w = unit r^(d-1)
    last, soft, turn = last_order(d, z['a'], w, loops), SOFT[d], lambda x: np.exp(1j * x)
    phase = 0.10 if d == 3 and loops == 2 else PHASE.get(d, abs(last.imag))
    volume, volume_phase = (0.1, 0.1) if d <= 3 else (0.2, 0.25)                # of the contact volume in the gas law
    q = spheres(d)
    return {
        'number of droplets': [({}, dict(shift=0.02))] if d == 2 else [({}, dict(loops=loops - 1))],
        **({'next term of the number': [({}, dict(terms=[(-0.6 / unit**2, -2., 0)]))]} if d == 2 else {'missing orders, same size': [({}, dict(shift=last.real))]} if d > 3 else {}),
        'phase of the number': [({}, dict(shift=1j * phase))], **({'form of the third loop': [({}, dict(form=c)) for c in THIRD['other_forms'].values()]} if loops == 3 else {}),
        **({'tension': [({}, dict(u3=14.6))]} if d > 2 else {}),
        'critical activity': [(dict(Yc=1 + q['Yc'][1] / abs(q['Yc'][0])), {})], 'critical pressure': [(dict(pc=1 + q['pc'][1] / abs(q['pc'][0])), {})], 'strength': [(dict(strength=1 + q['strength'][1] / q['strength'][0]), {})],
        'soft contact, |c_R|': [(dict(soft=(1 + soft[0], 1)), {})], 'soft contact, arg c_R': [(dict(soft=(turn(soft[1]), 1)), {})],
        'soft contact, |c_Q|': [(dict(soft=(1, 1 + soft[2])), {})], 'soft contact, arg c_Q': [(dict(soft=(1, turn(soft[3]))), {})],
        **({'measured soft contact': [(dict(soft=tuple(a / b for a, b in zip(soft_contact(d, True), soft_contact(d)))), {})], 'measured contact distance': [({}, dict(measured=True))]} if d > 2 else {}),
        **({'exponent of the edge': [(dict(powers=(SIGMA[d], SIGMA[d])), {})]} if SIGMA[d] else {}), 'next power': [(dict(powers=(0, x)), {}) for x in (0.05, -0.05)],
        'contact volume in the gas law': [({}, dict(ln_volume=volume)), ({}, dict(ln_volume=1j * volume_phase)), ({}, 'critical at the edge')], 'order of the gas law': [({}, dict(order=n)) for n in (2, 4, 5)],
        'gradual switching': [({}, dict(kind=lambda *a, p=W + k: SwitchedGas(p, *a))) for k in (0, -2, 2)], 'Taylor polynomial': [(dict(taylor=n), {}) for n in (4, 8)]}


def respond(d, loops=None):
    """changes of Delta, beta, nu, a for every source"""
    loops = loops or highest(d)
    J, q = CENTRAL[d], select(stored(), d, loops=loops)[CENTRAL[d]]
    x, M, slope, c, soft = np.array(q['x']), np.array(q['jacobian']), np.array(q['slope']), values(spheres(d)), soft_contact(d)
    options, frames = dict(largest=J + 1), {}

    def equations(on_solver, on_gas):
        constants = {**c, **{k: c[k] * on_solver.get(k, 1) for k in ('Yc', 'pc', 'strength')}}
        shift = on_solver.get('powers', (0., 0.))
        powers = c['sigma'] + shift[0], c['next_power'] + shift[1]
        constants['sigma'] = powers[0]
        s = Solver(d, lambda a: make_gas(d, a, **{'loops': loops, **on_gas}), constants, tuple(a * b for a, b in zip(soft, on_solver.get('soft', (1, 1)))), powers, taylor=on_solver.get('taylor', 6), a=q['a'], **options)
        same = powers == (c['sigma'], c['next_power']) and 'taylor' not in on_solver
        s.frames = frames if same else {}
        if 'kind' in on_gas:                                                    # the switched gas needs the critical activity at the edge
            s.make_gas = lambda a: at_critical(make_gas(d, a, **{'loops': loops, **on_gas}), constants['Yc'])
        z = s.at(x[0], x[1], np.exp(x[2]), J)
        if same:
            frames.update(s.frames)
        return z

    def at_critical(gas, Yc):
        edge = gas.at_edge
        gas.at_edge = lambda w: edge(w, Yc)
        return gas
    z0, out = equations({}, {}), {}
    solve = -np.linalg.pinv(M * WEIGHTS[:, None]) * WEIGHTS

    def move(dx, change=0.):
        return np.array([dx[0], dx[1], (dx[0] + dx[1]) / d, z0['a'] * (change + slope @ dx)])
    for name, cases in changes(d, z0, c, loops).items():
        moved = []
        for on_solver, on_gas in cases:
            if on_gas == 'critical at the edge':
                ln_volume = 0j
                for _ in range(4):
                    z = equations({}, dict(ln_volume=ln_volume))
                    ln_volume -= np.log(z['activity'])
            else:
                z = equations(on_solver, on_gas)
            moved.append(move(solve @ (z['equations'] - z0['equations']), np.log(z['a'] / z0['a'])))
        out[name] = max(moved, key=lambda v: abs(v[0]) + abs(v[1]))
    others = [-np.linalg.pinv(M * k[:, None]) @ (k * z0['equations']) for k in (np.ones(4), WEIGHTS * np.array([1, 2, 1, 2]))]
    out['least squares'] = max((move(dx) for dx in others), key=lambda v: abs(v[0]) + abs(v[1]))
    return {k: [float('%.3g' % x) for x in v] for k, v in out.items()}


def show(table, d, changes, loops=None):
    half = np.ptp(single_orders(table, d, loops), 0) / 2
    print('d = %g%s      changes of Delta, beta, nu, a in units of 10^-4' % (d, ', two loops' if loops else ''))
    for name, v in {**changes, 'orders J, half the spread': half}.items():
        print('   %-32s %7.1f %7.1f %7.1f %7.1f' % (name, *(1e4 * np.array(v))))
    total = np.sqrt(sum(np.array(v)**2 for v in changes.values()) + half**2)
    print('   %-32s %7.1f %7.1f %7.1f %7.1f' % ('total', *(1e4 * total)))
    if d > 2:
        q = select(table, d, loops=loops)[CENTRAL[d]]
        W = np.exp(q['x'][2])
        edge = last_order(d, q['a'], W * np.exp(1j * (d - 1) * np.pi * (q['x'][0] - 1.5)), loops)
        print('   last calculated order of ln g: %+.2f %+.2f i at the edge, %+.2f for a real barrier of the same size' % (edge.real, edge.imag, last_order(d, q['a'], W, loops).real))


CASES = ['%g' % d for d in DIMENSIONS] + ['3, two loops']


def case(name):
    """dimension, and number of loops if it is not the highest one"""
    d = float(name.split(',')[0])
    return int(d) if d == int(d) else d, 2 if 'two loops' in name else None


if __name__ == '__main__':
    table, file = stored(), DATA / 'exponents' / 'errors.json'
    old = json.loads(file.read_text(encoding='utf-8')) if file.exists() else {}
    if len(sys.argv) > 1:
        low_priority()
        new = {}
        for name in (CASES if sys.argv[1] == '--all' else sys.argv[1:]):
            d, loops = case(name)
            new[name] = respond(d, loops)
            show(table, d, new[name], loops)
            if name in old:
                print('   largest difference to the stored changes %.0e' % max(np.abs(np.array(v) - old[name][k]).max() for k, v in new[name].items()), flush=True)
            output('exponents/errors.json').write_text(json.dumps(new, indent=1) + '\n', encoding='utf-8', newline='\n')
    else:
        for name in CASES:
            d, loops = case(name)
            show(table, d, old[name], loops)
            x, e = result(table, d, loops)
            print('   Delta = %s, beta = %s, nu = %s, a = %s\n' % tuple(map(bracket, x, e)))
