"""Energy of a box with independent sides and of an ellipsoid near the critical shape, to second order: both are saddle points with one unstable direction.

In units in which the critical body has the size one, the energy (surface minus volume, divided by the barrier) is

    boxes with the sides 1 + g_i:                              e = sum_j prod_(i /= j) (1 + g_i) - (d - 1) prod_i (1 + g_i)
    ellipsoids (1 + g) B, symmetric matrix g, B a ball:        e = d S(g)/S(0) - (d - 1) det(1 + g),      S(g)/S(0) = det(1 + g) <|(1 + g)^(-1) n|>,

with the mean over the directions n.  For the ellipsoids, g_0 = g - tr(g)/d,

    e = 1 - [(d-1)/(2d)] (tr g)^2 + [(d+1)/(d+2)] tr g_0^2 + O(|g|^3).

    python calculations/hard_bodies/energies.py            5 s
"""
import sympy as sp


def boxes(d):
    """eigenvalues of the second derivatives, with their multiplicity"""
    g = sp.symbols('g1:%d' % (d + 1))
    e = sum(sp.prod([1 + g[i] for i in range(d) if i != j]) for j in range(d)) - (d - 1) * sp.prod([1 + x for x in g])
    return sp.hessian(e, g).subs({x: 0 for x in g}).eigenvals()


def ellipsoids(d):
    """orders 0 and 1 of the energy, and order 2 minus the formula above.  The mean is invariant under rotations, so that g is diagonal; <n_i^2> = 1/d, <n_i^2 n_j^2> = (1 + 2 delta_ij)/[d (d+2)]"""
    g, x, t = sp.symbols('g1:%d' % (d + 1), real=True), sp.symbols('x1:%d' % (d + 1), real=True), sp.symbols('t')
    s = -2 * t * sum(a * b for a, b in zip(x, g)) + 3 * t**2 * sum(a * b**2 for a, b in zip(x, g))                # |(1 + t g)^(-1) n|^2 = 1 + s, x_i = n_i^2
    root, mean = sp.expand(1 + s / 2 - s**2 / 8), 0
    for powers, c in sp.Poly(sp.expand(sum(root.coeff(t, k) * t**k for k in range(3))), *x).terms():
        mean += c * (1 if sum(powers) == 0 else sp.Rational(1, d) if sum(powers) == 1 else sp.Rational(3 if max(powers) == 2 else 1, d * (d + 2)))
    volume = sp.expand(sp.prod([1 + t * a for a in g]))
    e, trace = sp.expand(d * volume * mean - (d - 1) * volume), sum(g)
    formula = -sp.Rational(d - 1, 2 * d) * trace**2 + sp.Rational(d + 1, d + 2) * sum((a - trace / sp.Integer(d))**2 for a in g)
    return e.coeff(t, 0), sp.simplify(e.coeff(t, 1)), sp.simplify(sp.expand(e.coeff(t, 2) - formula))


if __name__ == '__main__':
    for d in (2, 3, 4):
        print('boxes, d = %d: eigenvalues of the second derivatives %s' % (d, ', '.join('%s (%d times)' % v for v in sorted(boxes(d).items()))))
    for d in (2, 3, 4):
        print('ellipsoids, d = %d: order 0: %s, order 1: %s, order 2 minus the formula: %s' % (d, *ellipsoids(d)))
