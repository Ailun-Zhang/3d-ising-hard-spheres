"""Volume that one critical droplet denies to another in d = 3, from the attraction measured in the metastable phase of the Ising model.

excluded_volume.py calculates range and strength of the attraction for large droplets.  Both have also been measured, in the metastable phase and next to a single droplet, at real and at complex fields
(data/contact/attraction_metastable.json).  With them the contact distance 2R + X follows from an integral over the gap s between the walls,

    X = int_0^infinity dt e^(-t) s(t),        Lambda' f(kappa s + ln(1 + s/2R)) = -t,        ln Lambda' = ln Lambda + fluctuations of size and shape,

on the path on which the weight of the pair falls from one to zero.  f(u) -> e^(-u) at large distance, and X is then (ln Lambda' + gamma_E - i pi)/kappa, as in excluded_volume.py.  At short distance
the walls overlap, and f must be known better.  Three forms are used:

    flat       two flat walls of phi^4 theory at a fixed distance, whose energy is 2 sinh(l/2)/[3 + sinh(l/2)^2]^(1/2) times that of one wall
    spheres    the same energy integrated over the facing caps of two spheres
    hard core  spheres that cannot come closer than the point at which this energy is singular

Lengths in units of the exponential correlation length xi_e.

    python calculations/droplets/contact/measured_attraction.py            40 s
"""
import json
import sys
from math import pi
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.contact.excluded_volume import C_L, C_V, MEASURED, Roughness, polar
from calculations.exponents.inputs import contact as calculated
from critical_droplets.solver.inputs import DATA, NUMBERS

SIGMA = MEASURED['Sigma']
OMEGA = 1 / (4 * pi * SIGMA)
NODES, WEIGHTS = np.polynomial.laguerre.laggauss(48)
FORMS = ('flat', 'spheres', 'hard core')
CLOSEST = 2 * np.arcsinh(np.sqrt(2))                                                # 2.29: the energy of two walls is singular at this distance on the path


def gap(e, form):
    """x = u + i pi for f(u) = -e"""
    e = np.asarray(e, complex)
    if form == 'flat':
        q = (1 + 6 * e)**2
        return 2 * np.arccosh(np.sqrt(3 * q / (q - 1)))
    # spheres: 6 e = x - ln 2 - 2 p,  x = 2 arsinh(2^(1/2) cosh p);  Newton's method, followed from small |e|
    size = np.abs(e)
    start = np.minimum(size, 1e-3)
    p = -np.log(2 * e / size * start) / 2
    for n in range(61):
        target = e / size * start * (size / start)**(n / 60)
        for _ in range(5):
            step = (2 * np.arcsinh(np.sqrt(2) * np.cosh(p)) - np.log(2) - 2 * p - 6 * target) / (2 * np.sqrt(2) * np.sinh(p) / np.sqrt(1 + 2 * np.cosh(p)**2) - 2)
            p = p - step * np.minimum(1, 0.5 / np.maximum(np.abs(step), 1e-30))
    x = 2 * np.arcsinh(np.sqrt(2) * np.cosh(p))
    return np.where(p.real < 0, CLOSEST + 0j, x) if form == 'hard core' else x


def volume(w, kappa, ln_strength, form, roughness, slope=None):
    """(d_c/2R)^3.  slope: d ln(tail)/d(relative volume), the change of the tail with the size of the droplet"""
    R = np.sqrt(w / (4 * pi / 3 * SIGMA) + 0j)
    slope = (kappa * R + 1 + kappa**2 * OMEGA) / 3 if slope is None else slope
    size = 3 * slope**2 / w * (1 - 7 / (18 * w))                                    # variance of the size of a critical droplet
    X = 3. - 3.3j

    def integral(ln_strength):
        u = gap(NODES * np.exp(-ln_strength), form) - 1j * pi
        s = u / kappa
        for _ in range(60):
            s = s - (kappa * s + np.log(1 + s / (2 * R)) - u) / (kappa + 1 / (2 * R + s))
        return WEIGHTS @ s, WEIGHTS @ s**2
    for _ in range(12):
        E, V, m = roughness.average(R, X, kappa, SIGMA)
        total = ln_strength + size / 2 - slope**3 / w**2 + E
        (new, square), last = integral(total), X
        X = new
        if abs(X - last) < 1e-4:
            break
    response = (integral(total + 1e-3)[0] - X) / 1e-3                               # dX/d ln(strength)
    correlation = sum((2 * l + 1) / (4 * pi * (l - 1) * (l + 2)) * m[l]**2 for l in range(2, roughness.lmax + 1)) - 1 / (8 * pi)
    d = 2 * R + X - 2 * correlation / (SIGMA * R)
    variance = square - X**2 + (V - size) * response**2
    W = {0: -size * response**2 / 2, **{l: (2 * l + 1) / (4 * pi * (l - 1) * (l + 2) * SIGMA) * (m[l] * response * (kappa + 1 / d))**2 for l in range(2, 7)}}
    return (d / (2 * R))**3 * np.exp((C_V * variance + sum(C_L[l] * W[l] for l in C_L)) / d**2)


def calculated_volume(w):
    """the same from the calculated attraction, Eq. of excluded_volume.py"""
    return np.exp(calculated(3, measured=True)(np.log(w / (4 * pi / 3 * NUMBERS['barrier']['Sigma_xi2'][0]) + 0j) / 2)[0])


if __name__ == '__main__':
    data, rough = json.loads((DATA / 'contact' / 'attraction_metastable.json').read_text()), Roughness(samples=4000)
    fit = data['range_fit']
    print('range 1/kappa of the attraction in units of its value at zero field\n    w    measured at two temperatures   fit     calculated   fit/calculated')
    for w, a, _, b, _ in data['range'][1:] + [[50, None, 0, None, 0]]:
        y, R = -0.2972 * w**-0.5, np.sqrt(w / (4 * pi / 3 * SIGMA))
        measured, theory = (1 + fit['c1'] * y + fit['c2'] * y * y)**-0.361, 1 / (1 - MEASURED['mu1'] / R + MEASURED['mu2'] / R**2)
        print('  %4g    %-28s   %.3f   %.3f        %.2f' % (w, '%.3f, %.3f' % (data['range_at_zero_field'][0] / a, data['range_at_zero_field'][1] / b) if a else '-', measured, theory, measured / theory))
    print('contact volume at complex field\n  |w|  arg w    measured attraction      calculated               measured/calculated         error')
    ratios = []
    for size, turn, k, dk, l, dl, e, de in data['complex_field'][1:]:
        w, kappa, ln_strength = size * np.exp(1j * turn), k + 1j * dk, l + 1j * dl
        v = {(form, more): np.log(volume(w, kappa, ln_strength, form, rough, None if not more else 1.05 * (kappa * np.sqrt(w / (4 * pi / 3 * SIGMA)) + 1 + kappa**2 * OMEGA) / 3)) for form in FORMS for more in (0, 1)}
        mean, v0 = np.mean(list(v.values())), v['hard core', 0]
        changes = [np.log(volume(w, kappa, ln_strength + x, 'hard core', rough)) - v0 for x in (e, 1j * de) if x] + [np.log(volume(w, 1.02 * kappa, ln_strength + 0.18 * kappa, 'hard core', rough)) - v0]
        spread = np.array(list(v.values())) - mean
        error = [np.sqrt(sum(part(c)**2 for c in changes) + np.std(part(spread))**2 + omitted**2) for part, omitted in ((np.real, 0.05), (np.imag, 0.03))]                 # and omitted orders
        q = np.exp(mean) / calculated_volume(w)
        ratios.append(q)
        print('  %3g   %.2f    %-22s   %-22s   %-24s    %.2f, %.2f' % (size, turn, polar(np.exp(mean)), polar(calculated_volume(w)), polar(q), *error))
    print('measured/calculated: modulus %.2f to %.2f, phase %.2f to %.2f' % (min(map(abs, ratios)), max(map(abs, ratios)), min(map(np.angle, ratios)), max(map(np.angle, ratios))))
