"""Coordination number q = 4.  (a) Closed contours in the plane of the cavity variable xi on which t is real, for u/u_c = 0.3, 0.9, 1; the
imaginary part of the density is positive on the solid and negative on the dashed part of the upper half.  Crosses: poles of the density at u = u_c.
(b) Signs of the coefficients L_n, n = 1 ... 60, against the temperature T/T_c = ln(u_c)/ln(u): positive (light), negative (dark)."""
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from mpmath import mp, mpf

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import GREY, plt, save
from calculations.bethe_lattice.coefficients import polynomial, prefactor

Q, UC, ORDERS, LOW, HIGH = 4, 0.25, 60, 0.6, 2.0
POSITIVE, NEGATIVE, LIGHT = '#1f5fa8', '#c8384c', '#dce8f4'
MM = 1 / 25.4
fig = plt.figure(figsize=(119 * MM, 68 * MM))
a, b = fig.add_axes([9.5 / 119, 9 / 68, 54 / 119, 54 / 68]), fig.add_axes([77 / 119, 9 / 68, 40.5 / 119, 54 / 68])


def radius(u, theta):
    phi = theta / (Q - 1)
    A = (np.sin(theta - phi) - u * np.sin(theta + phi)) / np.sin(phi)
    return 2 / (A + np.sqrt(np.maximum(A * A - 4 * u, 0)))


# ------------------------------------------------------------------------------------------------------------------------------------- (a) contours
turn, s = np.pi - np.pi / Q, np.linspace(0, 2 * np.pi, 721)
a.plot(2 * np.cos(s), 2 * np.sin(s), color=GREY, lw=0.6, ls=(0, (6, 1.6, 1, 1.6)), zorder=1)                                                          # |xi| = u_c^(-1/2)
a.axhline(0, color='0.55', lw=0.5, zorder=0)
a.plot([0, 2.13 * np.cos(turn)], [0, 2.13 * np.sin(turn)], color='0.15', lw=0.7, ls=(0, (1, 1.5)), zorder=1)
for ratio, width, angle in ((0.3, 1.1, -0.36), (0.9, 1.1, -0.20), (1.0, 1.7, -0.24)):
    for low, high, color, style in ((1e-6, turn, POSITIVE, '-'), (turn, np.pi - 1e-6, NEGATIVE, (0, (2.6 / width, 1.1 / width)))):
        t = np.linspace(low, high, 600)
        r = radius(ratio * UC, t)
        a.plot(r * np.cos(t), r * np.sin(t), color=color, lw=width, ls=style, zorder=3)
    t = np.linspace(1e-6, np.pi - 1e-6, 900)
    r = radius(ratio * UC, t)
    a.plot(r * np.cos(t), -r * np.sin(t), color='0.4', lw=0.6 if ratio < 1 else 1.0, zorder=2)
    r = radius(ratio * UC, -angle)
    a.text(r * np.cos(angle), r * np.sin(angle), '$%g$' % ratio, ha='center', va='center', fontsize=7.5, bbox=dict(fc='white', ec='none', pad=0.5), zorder=7)
a.plot([-1, -1], [3**.5, -3**.5], 'x', ms=5, mew=1.2, color='k', zorder=5)
a.plot([0, -1], [0, 0], 'o', ms=2.6, color='k', zorder=6)
for x, y, text, ha, va in ((-0.02, -0.10, '$0$', 'center', 'top'), (-1.08, -0.09, '$-1$', 'right', 'top'), (-0.86, 1.60, r'$\xi_+$', 'left', 'center'), (-0.86, -1.60, r'$\xi_-$', 'left', 'center'),
                           (-1.58, 1.58, r'$\theta_0$', 'right', 'bottom')):
    a.text(x, y, text, ha=ha, va=va)
a.text(0.52, 1.10, r'${\rm Im}\,R>0$', color=POSITIVE, va='bottom')
a.text(-0.80, 0.47, r'${\rm Im}\,R<0$', color=NEGATIVE, ha='right', va='center')
a.set(xlim=(-2.2, 2.2), ylim=(-2.2, 2.2), xticks=range(-2, 3), yticks=range(-2, 3))
a.set_xlabel(r'${\rm Re}\,\xi$', labelpad=2)
a.set_ylabel(r'${\rm Im}\,\xi$', labelpad=0)

# ---------------------------------------------------------------------------------------------------------------------------------------- (b) signs
mp.dps = 60
G, grid, zeros = prefactor(ORDERS), np.linspace(LOW, HIGH, 561), {}
u = [mpf(UC)**(1 / mpf(y)) for y in grid]
for n in range(1, ORDERS + 1):
    c = [mpf(int(x)) for x in polynomial(F(Q), n, G)][::-1]                          # integers for integer q
    value = [mp.polyval(c, x) for x in u]
    assert value[0] > 0
    zeros[n] = []
    for i in range(len(grid) - 1):
        if value[i] * value[i + 1] < 0:
            low, high = grid[i], grid[i + 1]
            for _ in range(12):
                middle = (low + high) / 2
                low, high = (middle, high) if (mp.polyval(c, mpf(UC)**(1 / mpf(middle))) > 0) == (value[i] > 0) else (low, middle)
            zeros[n].append((low + high) / 2)
b.set_facecolor(LIGHT)
for k in range((max(map(len, zeros.values())) + 1) // 2):                            # band k: from the zero 2k to the zero 2k + 1
    n = [n for n in zeros if len(zeros[n]) > 2 * k]
    edges = np.repeat([[zeros[i][2 * k], zeros[i][2 * k + 1] if len(zeros[i]) > 2 * k + 1 else HIGH] for i in n], 2, axis=0)
    b.fill_between(np.ravel([(i - 0.5, i + 0.5) for i in n]), edges[:, 0], edges[:, 1], color=NEGATIVE, lw=0)
b.axhline(1, color='k', lw=0.9)
b.set(xlim=(0.5, ORDERS + 0.5), ylim=(LOW, HIGH), xticks=[1, 10, 20, 30, 40, 50, 60], yticks=np.arange(0.6, 2.01, 0.2))
b.set_xlabel('order $n$', labelpad=2)
b.set_ylabel(r'$T/T_{\rm c}$', labelpad=3)
b.text(30.5, 0.80, 'all $L_n>0$', ha='center', va='center')
b.text(47.5, 1.187, '$L_n<0$', ha='center', va='center', fontsize=7, color='white', rotation=-6)
for ax, text in ((a, '(a)'), (b, '(b)')):
    ax.text(0, 1.03, text, transform=ax.transAxes)
print('lowest zero T/T_c of L_n: ' + ', '.join('%.4f (n = %d)' % (zeros[n][0], n) for n in (5, 10, 20, 40, 60)))
save(fig)
