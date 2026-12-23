"""Critical points xi_n = h/m^(15/8) of the two-dimensional Ising field theory continued around h = 0.  n = 1 is the Yang-Lee edge.

At a critical point of the Yang-Lee class the lowest gap on a circle of circumference R obeys (E_1 - E_0) R = 4 pi/5.  This complex equation is solved for xi (m = 1), first
with the truncation level 12, then with nested spaces up to the level Lmax and extrapolation in the level.

    python calculations/yang_lee_edge/field_theory_2d/critical_points.py                      n = 1 at level 18 (10 s); exact position: |xi| = 0.1893530, 247.5 degrees
    python calculations/yang_lee_edge/field_theory_2d/critical_points.py 20 "2:-70:12.6,14"   level, then  n : phase of the mass in degrees : circumferences;  20 s a point

All points used: data/field_theory_2d/critical_points.jsonl.  Lmax must be at least 16 for the extrapolation in the level.
"""
import json
import sys
from math import pi
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.yang_lee_edge.field_theory_2d import eigenstates as S
from critical_droplets.solver.inputs import DATA, output

SB, DEG = 1.357838341706595, pi / 180
Lmax, LC = int(sys.argv[1]) if len(sys.argv) > 1 else 18, 12
TARGET = 4 * pi / 5


def two_levels(f, z, Ga, Gb, Ma, Mb):
    """two levels nearest to the predictions (Ga, Gb) at xi = z"""
    ax, phi = abs(z), np.degrees(np.angle(z)) % 360
    G, M, E, U = f.nearest(ax, phi, (Ga + Gb) / 2, nv=8, it=6)
    ia = int(np.argmin(abs(G - Ga) + 0.004 * abs(M - Ma)))
    d = abs(G - Gb) + 0.004 * abs(M - Mb); d[ia] = 9e9
    ib = int(np.argmin(d))
    if E[ib].real < E[ia].real: ia, ib = ib, ia
    return G[ia], M[ia], E[ia], U[:, ia], G[ib], M[ib], E[ib], U[:, ib]


def coarse(f, z, G0, M0):
    ax, phi = abs(z), np.degrees(np.angle(z)) % 360
    w, G, M, U = f.full(ax, phi)
    k = int(np.argmin(abs(G - G0) + 0.01 * abs(M - M0)))
    sols = []
    for c in np.argsort(abs(w - w[k]))[1:4]:
        a, b = (k, int(c)) if w[k].real < w[c].real else (int(c), k)
        st = (G[a], M[a], w[a], U[:, a], G[b], M[b], w[b], U[:, b])
        zz = [z, z * 1.003]
        ff = []
        s = st
        for q in zz:
            s = two_levels(f, q, s[0] - s[1] * (q - z), s[4] - s[5] * (q - z), s[1], s[5]); ff.append((s[6] - s[2]) * f.r - TARGET)
        for it in range(30):
            den = ff[-1] - ff[-2]
            if abs(den) < 1e-13: break
            stp = -ff[-1] * (zz[-1] - zz[-2]) / den
            if abs(stp) > 0.03 * abs(z): stp *= 0.03 * abs(z) / abs(stp)
            q = zz[-1] + stp
            s = two_levels(f, q, s[0] - s[1] * stp, s[4] - s[5] * stp, s[1], s[5])
            zz.append(q); ff.append((s[6] - s[2]) * f.r - TARGET)
            if abs(ff[-1]) < 1e-9: break
        if abs(ff[-1]) < 1e-6:
            sols.append((abs(zz[-1] - z), zz[-1], s))
    sols.sort(key=lambda t: t[0])
    return sols


def refine(phim, r, z, xa, xb, Lmin=9):
    m = np.exp(1j * phim * DEG); ph = 1 if m.real > 0 else -1
    mod = S.model(Lmax, ph).set(m * ph, r)
    Ls = list(range(Lmin, Lmax + 1))
    conv = np.exp(1j * 15 * phim / 8 * DEG)

    def ev(q):
        Ea, sa, _, va = S.nested(mod, q * conv, xa, LC, Ls, L0=9)
        Eb, sb, _, vb = S.nested(mod, q * conv, xb, LC, Ls, L0=9)
        g, dg = S.extrap_err(Ls, (Eb - Ea) * r)
        return g - TARGET, dg, Ea, Eb, sa, sb
    zz = [z, z * 1.002]; rec = [ev(q) for q in zz]
    slope = (rec[1][0] - rec[0][0]) / (zz[1] - zz[0])
    for it in range(8):
        q = zz[-1] - rec[-1][0] / ((rec[-1][0] - rec[-2][0]) / (zz[-1] - zz[-2]))
        zz.append(q); rec.append(ev(q))
        if abs(rec[-1][0]) < 1e-8: break
    Fa, dFa = S.extrap_err(Ls, rec[-1][2])
    ma, _ = S.extrap_err(Ls, rec[-1][4]); mb, _ = S.extrap_err(Ls, rec[-1][5])
    a = phim * DEG
    F = Fa / r + pi / 15 / r**2
    G = F * np.exp(-2j * a) - 2j * a / (8 * pi)
    return zz[-1], rec[-1][1] / abs(slope), G, dFa / r, -ma * np.exp(-1j * a / 8), -mb * np.exp(-1j * a / 8)


def start_guess(n):
    """modulus and phase (degrees) of xi_n, four digits"""
    tab = {1: (0.18935, 247.5), 2: (0.09314, 256.70), 3: (0.061785, 260.30), 4: (0.04623, 262.22), 5: (0.03693, 263.40), 6: (0.03076, 264.25), 7: (0.02635, 264.90), 8: (0.02305, 265.40)}
    return tab[n]


g_ser = lambda x: -SB * x - 0.0489532897203 * x**2 + 0.0388639290 * x**3 - 0.068362121 * x**4
if __name__ == '__main__':
    stored = [json.loads(l) for l in open(DATA / 'field_theory_2d' / 'critical_points.jsonl')]
    with open(output('field_theory_2d/critical_points.jsonl'), 'w', newline='\n') as out:
        for job in sys.argv[2:] or ['1:-60:9']:
            n, phim, rs = job.split(':')
            n, phim = int(n), float(phim)
            ax, ph = start_guess(n)
            z = ax * np.exp(1j * ph * DEG)
            for r in map(float, rs.split(',')):
                f = S.Frame(phim, r, LC)
                sols = coarse(f, z, g_ser(z), 1.8)
                if not sols:
                    print('n = %d, r = %.1f: no solution at level %d' % (n, r, LC))
                    continue
                _, zc, s = sols[0]
                zr, ze, G, dG, ma, mb = refine(phim, r, zc, s[3], s[7])
                z = zr if abs(zr - zc) < 0.02 * abs(zc) else zc
                out.write(json.dumps(dict(n=n, phim=phim, r=r, Lmax=Lmax, xi=[zr.real, zr.imag], err=ze, G=[G.real, G.imag], dG=dG)) + '\n')
                same = [complex(*q['xi']) for q in stored if (q['n'], q['phim'], q['r'], q['Lmax']) == (n, phim, r, 20)]
                print('n = %d, circumference %.1f: |xi| = %.7f, arg xi = %.4f degrees, relative error of the truncation %.0e%s' % (
                    n, r, abs(zr), np.degrees(np.angle(zr)) % 360, ze / abs(zr), ';  stored (level 20): %.7f, %.4f' % (abs(same[0]), np.degrees(np.angle(same[0])) % 360) if same else ''), flush=True)
