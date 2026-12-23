"""Fluctuations around one critical droplet: the graphs of one, two, and three loops.  Lines: propagators in the background of the droplet;  dots: cubic and quartic vertices.

The program generates all connected graphs whose points have three or four lines, and compares them with the drawing: three graphs of two loops, twelve of three loops.  In calculations/droplets/three_loop those
with a closed line at a point are contained in the shift of the profile and in the self-energy."""
import itertools
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from style import BLUE, CM, COLUMN, INK, plt, save

UP, RIGHT, LEFT = np.pi / 2, 0., np.pi
# points;  lines (from, to, height of the arc);  closed lines (point, direction).  A circle through the last three points of the tetrahedron is drawn separately
GRAPHS = {
    'three lines': ([(-.4, 0), (.4, 0)], [(0, 1, .4), (0, 1, 0), (0, 1, -.4)], []), 'figure-eight': ([(0, 0)], [], [(0, LEFT), (0, RIGHT)]), 'dumbbell': ([(-.22, 0), (.22, 0)], [(0, 1, 0)], [(0, LEFT), (1, RIGHT)]),
    'tetrahedron': ([(0, .04), (0, .46), (-.3637, -.21), (.3637, -.21)], [(0, 1, 0), (0, 2, 0), (0, 3, 0)], []),
    'two pairs, four points': ([(-.38, .30), (.38, .30), (-.38, -.30), (.38, -.30)], [(0, 1, .16), (0, 1, -.16), (2, 3, .16), (2, 3, -.16), (0, 2, 0), (1, 3, 0)], []),
    'two pairs, three points': ([(0, .35), (-.40, -.33), (.40, -.33)], [(0, 1, .13), (0, 1, -.13), (0, 2, .13), (0, 2, -.13), (1, 2, 0)], []),
    'four lines': ([(-.42, 0), (.42, 0)], [(0, 1, .42), (0, 1, .15), (0, 1, -.15), (0, 1, -.42)], []),
    'loop on a line': ([(0, .16), (-.40, -.22), (.40, -.22)], [(1, 0, .09), (0, 2, .09), (1, 2, 0), (1, 2, -.34)], [(0, UP)]),
    'tail with a pair': ([(-.34, 0), (-.04, 0), (.40, .30), (.40, -.30)], [(0, 1, 0), (1, 2, .06), (1, 3, -.06), (2, 3, .17), (2, 3, -.17)], [(0, LEFT)]),
    'tail with three lines': ([(-.10, 0), (-.44, 0), (.52, 0)], [(0, 1, 0), (0, 2, .31), (0, 2, 0), (0, 2, -.31)], [(1, LEFT)]),
    'three tails': ([(0, -.08), (0, .16), (-.21, -.20), (.21, -.20)], [(0, 1, 0), (0, 2, 0), (0, 3, 0)], [(1, UP), (2, UP + 2 * np.pi / 3), (3, UP + 4 * np.pi / 3)]),
    'pair with two loops': ([(-.26, 0), (.26, 0)], [(0, 1, .26), (0, 1, -.26)], [(0, LEFT), (1, RIGHT)]), 'pair, loop, and tail': ([(-.38, 0), (.46, 0), (.14, 0)], [(0, 2, .26), (0, 2, -.26), (2, 1, 0)], [(0, LEFT), (1, RIGHT)]),
    'pair with two tails': ([(-.55, 0), (-.25, 0), (.25, 0), (.55, 0)], [(0, 1, 0), (1, 2, .25), (1, 2, -.25), (2, 3, 0)], [(0, LEFT), (3, RIGHT)]),
    'chain of loops': ([(0, -.18), (-.36, -.18), (.36, -.18)], [(0, 1, 0), (0, 2, 0)], [(0, UP), (1, LEFT), (2, RIGHT)])}
SCALE = {'chain of loops': .78, 'pair, loop, and tail': .74, 'pair with two tails': .70, 'tail with a pair': .92, 'pair with two loops': .82, 'three tails': .90, 'tail with three lines': .86}
TWO, THREE = list(GRAPHS)[:3], list(GRAPHS)[3:]


def lines(name):
    _, straight, closed = GRAPHS[name]
    return [q[:2] for q in straight] + [(i, i) for i, _ in closed] + ([(1, 2), (2, 3), (1, 3)] if name == 'tetrahedron' else [])


def class_of(n, edges):
    """representative of the graph under permutations of its n points"""
    return n, min(tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in edges)) for p in itertools.permutations(range(n)))


def all_graphs(loops):
    """connected graphs with cubic and quartic points:  loops - 1 = (cubic points)/2 + (quartic points)"""
    found = set()

    def extend(pairs, free, edges):
        if not pairs:
            reached = {0}
            for _ in free:
                reached |= {j for e in edges for j in e if set(e) & reached}
            if not any(free) and len(reached) == len(free):
                found.add(class_of(len(free), edges))
            return
        (i, j), rest = pairs[0], pairs[1:]
        for k in range((free[i] // 2 if i == j else min(free[i], free[j])) + 1):
            left = list(free)
            left[i] -= k
            left[j] -= k
            extend(rest, left, edges + [(i, j)] * k)
    for quartic in range(loops):
        free = [4] * quartic + [3] * 2 * (loops - 1 - quartic)
        extend(list(itertools.combinations_with_replacement(range(len(free)), 2)), free, [])
    return found


def arc(p, q, height):
    """points of the arc from p to q"""
    p, q, t = np.array(p, float), np.array(q, float), np.linspace(0, 1, 60)[:, None]
    chord = np.hypot(*(q - p))
    height = np.sign(height) * min(abs(height), .4985 * chord)
    if height == 0:
        return p + (q - p) * t
    normal, radius = np.array([p[1] - q[1], q[0] - p[0]]) / chord, (chord**2 / 4 + height**2) / (2 * abs(height))
    center = (p + q) / 2 - normal * np.sign(height) * (radius - abs(height))
    start, turn = np.arctan2(*(p - center)[::-1]), 2 * np.arcsin(chord / (2 * radius))
    angle = start - np.sign(height) * turn * t
    return center + radius * np.concatenate([np.cos(angle), np.sin(angle)], 1)


def draw(ax, name, x, y):
    style, s, (at, straight, closed) = dict(color=BLUE, lw=1.15, zorder=2), SCALE.get(name, 1.), GRAPHS[name]
    at, circle = np.array(at) * s + (x, y), np.linspace(0, 2 * np.pi, 120)
    for i, j, height in straight:
        ax.plot(*arc(at[i], at[j], height * s).T, **style)
    if name == 'tetrahedron':
        radius = np.hypot(*(at[1] - at[0]))
        ax.plot(at[0, 0] + radius * np.cos(circle), at[0, 1] + radius * np.sin(circle), **style)
    for i, direction in closed:
        r = .235 * s
        c = at[i] + r * np.array([np.cos(direction), np.sin(direction)])
        ax.plot(c[0] + r * np.cos(circle), c[1] + r * np.sin(circle), **style)
    ax.plot(*at.T, 'o', ms=3.0, color=INK, zorder=4)


for loops, names in ((2, TWO), (3, THREE)):
    drawn, every = {class_of(len(GRAPHS[n][0]), lines(n)) for n in names}, all_graphs(loops)
    print('%d loops: %d graphs, %d drawn, the same: %s' % (loops, len(every), len(names), drawn == every))
fig = plt.figure(figsize=(COLUMN, 6.9 * CM))
a = fig.add_axes([0, 0, 1, 1])
a.set_axis_off()
a.set_aspect('equal')
columns, rows, circle = [1.55, 3.15, 4.75, 6.35], {1: 5.35, 2: 4.10, 3: 2.80}, np.linspace(0, 2 * np.pi, 100)
a.plot(columns[0] + .36 * np.cos(circle), rows[1] + .36 * np.sin(circle), color=BLUE, lw=1.15)
for i, name in enumerate(TWO):
    draw(a, name, columns[i], rows[2])
for i, name in enumerate(THREE):
    draw(a, name, columns[i % 4], rows[3] - (0, 1.32, 2.42)[i // 4])
for n, word in ((1, 'one\nloop'), (2, 'two\nloops'), (3, 'three\nloops')):
    a.text(-.10, rows[n], word, va='center', ha='left', fontsize=8.5, linespacing=1.05)
a.set(xlim=(-.20, 7.15), ylim=(-.10, 5.82))
save(fig)
