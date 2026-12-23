"""Map of the seven papers on the front page.  A ball is a paper, its size the weight in the whole; an arrow says what one paper gives to another one.  Small dots: where the ideas come from and where they go.

    python papers/map.py          5 s; writes build/papers/map.png
"""
import sys
from pathlib import Path

import numpy as np
from matplotlib.patches import FancyArrowPatch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from style import BLUE, GREEN, GREY, INK, LIGHT_FROM, ORANGE, output, plt, report, rgb

W, H = 7.0, 3.85                                                                    # inches
fig = plt.figure(figsize=(W, H))
page = fig.add_axes([0, 0, 1, 1])
page.set(xlim=(0, W), ylim=(0, H))
page.axis('off')


def ball(color, n=700, size=1.02):
    """lit from the upper left, with a transparent surrounding"""
    h = LIGHT_FROM + [0, 0, 1]
    h = h / np.linalg.norm(h)
    x, y = np.meshgrid(np.linspace(-size, size, n), np.linspace(size, -size, n))
    r = np.hypot(x, y)
    z = np.sqrt(1 - np.clip(r, 0, .998)**2)
    d, s = np.clip(x * LIGHT_FROM[0] + y * LIGHT_FROM[1] + z * LIGHT_FROM[2], 0, 1), np.clip(x * h[0] + y * h[1] + z * h[2], 0, 1)**38
    c = rgb(color) * (.52 + .60 * d)[..., None] + .16 * d[..., None] + (.24 * s)[..., None] + .16 * ((1 - z)**2.5)[..., None]
    return np.dstack([np.clip(c, 0, 1), np.clip((1 - r) * n / (2 * size) + .5, 0, 1)])


#         x     y     r    color   name, position of the name
PAPERS = {
    1: (3.50, 2.12, .66, BLUE, None),
    2: (3.50, .72, .40, '#5b8fc9', ('Critical droplets\nas hard spheres', 'the full account', .50, .05, 'left')),
    4: (.92, 3.06, .33, GREEN, ('Hard cubes', None, 0, -.45, 'center')),
    6: (.62, 1.94, .33, GREEN, ('Hard bodies', None, 0, -.45, 'center')),
    7: (1.02, .80, .40, GREEN, ('False vacuum', None, 0, -.52, 'center')),
    3: (6.12, 2.66, .40, ORANGE, ('Bubbles and mesons', None, .04, -.53, 'center')),
    5: (6.22, 1.22, .28, '#8c8c8c', ('Bethe lattice', 'a solvable counterpart', 0, -.50, 'center')),
}


def arrow(start, end, text='', bend=0., at=.5, off=.075, color=INK, style='-|>', dashed=False, gap=(.05, .06), size=7.6):
    """curved arrow between two circles (x, y, r), with the text along it"""
    p, q = np.array(start[:2], float), np.array(end[:2], float)
    v = q - p
    c = (p + q) / 2 + bend * np.array([v[1], -v[0]])                                # control point of the curve
    t = np.linspace(0, 1, 2001)[:, None]
    B = (1 - t)**2 * p + 2 * t * (1 - t) * c + t**2 * q
    inside = (np.hypot(*(B - p).T) > start[2] + gap[0]) & (np.hypot(*(B - q).T) > end[2] + gap[1])
    B = B[inside]
    head = '-|>,head_length=4.2,head_width=2.1' if style == '-|>' else style
    page.plot(*B[:-25].T, color=color, lw=1.05, ls=(0, (3, 2.4)) if dashed else '-', zorder=2, solid_capstyle='round')
    if style == '-|>':
        page.add_patch(FancyArrowPatch(B[-60], B[-1], arrowstyle=head, lw=1.05, color=color, shrinkA=0, shrinkB=0, zorder=2))
    if text:
        s = np.r_[0, np.cumsum(np.hypot(*np.diff(B, axis=0).T))]
        k = np.searchsorted(s, at * s[-1])
        d = B[min(k + 20, len(B) - 1)] - B[max(k - 20, 0)]
        a = np.degrees(np.arctan2(d[1], d[0]))
        a = a - 180 if a > 90 else a + 180 if a < -90 else a
        n = np.array([-np.sin(np.radians(a)), np.cos(np.radians(a))])
        page.text(*(B[k] + off * n), text, rotation=a, rotation_mode='anchor', ha='center', va='center' if off < 0 else 'baseline', fontsize=size, color=color, zorder=3)


def dot(x, y, text, dx, dy, ha):
    page.plot(x, y, 'o', ms=4.6, color='#b0b0b0', zorder=4)
    page.text(x + dx, y + dy, text, ha=ha, va='center', fontsize=7.6, color=GREY, linespacing=1.05)
    return x, y, .035


DARK = {1: BLUE, 4: '#156b55', 6: '#156b55', 7: '#156b55', 3: '#b34c10', 5: GREY}
arrow(PAPERS[4], PAPERS[1], 'exact at low temperature', -.07, color=DARK[4], at=.47)
arrow(PAPERS[6], PAPERS[1], 'droplets may fluctuate in size and shape', 0, color=DARK[6], at=.5)
arrow(PAPERS[7], PAPERS[1], 'no singularity before the edge', .07, color=DARK[7], at=.47)
arrow(PAPERS[1], PAPERS[2], '', 0, color=BLUE, style='-')
arrow(PAPERS[1], PAPERS[3], 'bubbles exclude each other', -.13, color=DARK[3], at=.52)
arrow(PAPERS[3], PAPERS[1], 'distance in two dimensions', -.13, color=DARK[3], at=.56, off=-.10)
arrow(PAPERS[1], PAPERS[5], 'metastable state ends at a real field', .10, color=GREY, style='-', dashed=True, at=.50, size=7.3)
soap = dot(3.50, 3.62, "Alexandrov's theorem on soap bubbles", .10, 0, 'left')
arrow(soap, PAPERS[1], '', 0, color='#b0b0b0')
lee = dot(2.16, .30, 'theorem of\nLee and Yang', .10, 0, 'left')
arrow(lee, PAPERS[7], '', .10, color='#b0b0b0')
lab = dot(6.66, 3.50, 'quantum simulators', -.10, 0, 'right')
arrow(PAPERS[3], lab, '', .10, color='#b0b0b0')
use = dot(5.14, .22, 'fluids, magnets, QCD', .10, 0, 'left')
arrow(PAPERS[2], use, 'equation of state', .06, color=BLUE, at=.56, off=-.10)
for x, y, text, color in ((.92, 3.62, 'theorems behind it', GREEN), (2.92, 2.90, 'the core', BLUE), (5.62, 3.18, 'what follows', ORANGE)):
    page.text(x, y, text, ha='center', va='center', fontsize=9.4, style='italic', color=color)
for k, (x, y, r, color, name) in PAPERS.items():
    e = 1.02 * r
    page.imshow(ball(color), extent=(x - e, x + e, y - e, y + e), zorder=5, interpolation='lanczos')
    if k == 1:
        page.text(x, y + .23, '1', ha='center', va='center', fontsize=15, color='white', weight='bold', zorder=6)
        page.text(x, y - .13, '3D Ising\nfrom hard spheres', ha='center', va='center', fontsize=8.6, color='white', weight='bold', zorder=6, linespacing=1.05)
        continue
    page.text(x, y - .01, str(k), ha='center', va='center', fontsize=12, color='white', weight='bold', zorder=6)
    head, sub, dx, dy, ha = name
    lines = head.count('\n') + 1
    page.text(x + dx, y + dy + (.075 if sub else 0), head, ha=ha, va='center', fontsize=8.8, weight='bold', zorder=6, linespacing=1.1)
    if sub:
        page.text(x + dx, y + dy - .025 - .072 * lines, sub, ha=ha, va='center', fontsize=8, zorder=6)
page.set(xlim=(0, W), ylim=(0, H))
fig.savefig(output('papers/map.png'), dpi=300)
print('build/papers/map.png   ' + report(fig))
