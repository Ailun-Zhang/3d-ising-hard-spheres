"""Zeros of the partition function of rods whose lengths fluctuate, in the plane of the activity z: exact calculation for a purely oscillating weight.

The rods lie on a line, with their left ends in an interval of length L = 10.5.  A rod of the length l, |l - 1| <= 0.045, has the weight z f(l), f proportional to exp[10^7 i (l - 1)^2], int f = 1.  The
moduli add up to int |f| = 161.  N rods in a given order have the volume (L - l_1 - ... - l_(N-1))^N/N!, a polynomial in the lengths, for N <= 11, and 12 rods do not fit in.  The partition function is
therefore a polynomial of degree 11 in z,

    Xi(z) = sum_N c_N z^N,      c_N = (1/N!) sum_j binomial(N, j) (L - N + 1)^(N-j) (-1)^j E[S^j],      S: sum of N - 1 independent numbers l - 1 with the weight f,

and its coefficients follow exactly from the moments of f.  All numbers have 60 digits.  For rods of length one S = 0.

    python calculations/hard_bodies/zeros_of_rods.py            1 s; writes build/hard_bodies/zeros_of_rods.json and compares it with data/hard_bodies/zeros_of_rods.json
"""
import json
import sys
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.inputs import DATA, output

mp.mp.dps = 60
LENGTH, RATE, WIDTH, LARGEST = mp.mpf('10.5'), mp.mpf(10)**7, mp.mpf('0.045'), 11
STORED = DATA / 'hard_bodies' / 'zeros_of_rods.json'


def moments():
    """int v^k exp(i RATE v^2) dv over |v| < WIDTH, k = 0 ... 11"""
    a = mp.sqrt(-1j * RATE)
    m = [mp.mpf(0)] * (LARGEST + 1)
    m[0] = mp.sqrt(mp.pi) / a * mp.erf(a * WIDTH)
    for k in range(2, LARGEST + 1, 2):
        m[k] = (2 * WIDTH**(k - 1) * mp.exp(1j * RATE * WIDTH**2) - (k - 1) * m[k - 2]) / (2j * RATE)
    return m


def coefficients(m):
    """c_0 ... c_11 for the normalized moments m[k] of l - 1"""
    S, c = [mp.mpf(1)] + [mp.mpf(0)] * LARGEST, [mp.mpf(1)]
    for N in range(1, LARGEST + 1):
        if N > 1:
            S = [mp.fsum(mp.binomial(j, i) * S[i] * m[j - i] for i in range(j + 1)) for j in range(LARGEST + 1)]
        c.append(mp.fsum(mp.binomial(N, j) * (LENGTH - N + 1)**(N - j) * (-1)**j * S[j] for j in range(N + 1)) / mp.factorial(N))
    return c


def roots(c):
    return sorted(mp.polyroots(c[::-1], maxsteps=1000, extraprec=400), key=abs)


if __name__ == '__main__':
    m = moments()
    fluctuating, equal = coefficients([x / m[0] for x in m]), coefficients([mp.mpf(1)] + [mp.mpf(0)] * LARGEST)
    zeros = {'equal': roots(equal), 'fluctuating': roots(fluctuating)}
    moduli = 2 * WIDTH / abs(m[0])
    print('sum of the moduli int |f| = %.1f;  critical activity of equal rods -1/e = %.5f' % (moduli, -mp.exp(-1)))
    print('   zero of equal rods     displacement for fluctuating lengths')
    for a, b in zip(zeros['equal'], zeros['fluctuating']):
        print('  %16.6f         %+.1e %+.1e i' % (a.real, (b - a).real, (b - a).imag))
    print('largest displacement of the four zeros closest to the critical activity: %.1e' % max(abs(b - a) for a, b in list(zip(zeros['equal'], zeros['fluctuating']))[:4]))
    circle = [mp.mpf('0.99') / mp.e * mp.expjpi(mp.mpf(k) / 100) for k in range(200)]
    print('largest difference of the free energies per length for |z| = 0.99/e: %.1e' % max(abs(mp.log(mp.polyval(fluctuating[::-1], z) / mp.polyval(equal[::-1], z))) / LENGTH for z in circle))
    result = {k: [[float(x.real), float(x.imag)] for x in v] for k, v in zeros.items()}
    output('hard_bodies/zeros_of_rods.json').write_text(json.dumps(result, indent=0) + '\n', encoding='utf-8', newline='\n')
    if STORED.exists():
        stored = json.loads(STORED.read_text(encoding='utf-8'))
        print('largest relative difference to the stored zeros %.0e' % max(abs(complex(*a) / complex(*b) - 1) for k in stored for a, b in zip(result[k], stored[k])))
