"""Two loops of the surface fluctuations of a critical droplet in d = 3: the density of droplets acquires the factor

    ln C(w) = ln C - (1/3) ln(w)/w + a1/w + ...

The coefficient of the logarithm depends on no coupling of the interface.

Action of a surface r(n) over the sphere S^n in the variable chi, r = R (1 + n chi/2)^(2/n):

    S = Sigma R^n Int [1/(n+1) + |grad chi|^2/2 - n chi^2/2 - n(n+2)/12 chi^3 - n(n+2)(2-n)/96 chi^4 - |grad chi|^4/8 + ...].

The two-loop term is X(n)/(Sigma R^n).  Dimensional regularization, n = 2 - eps: X = x1/eps + x0 + ..., x1 = -1/pi.  With the counterterms of the rigidity,
b Int K^2/eps and b_chi Int R_s/eps (b = 1/4 pi, b_chi = -5/24 pi), and the exact response Y_K, Y_chi of the one-loop term to them, the coefficient of
ln R/(Sigma R^2) is 2 x1 + b Y_K + b_chi Y_chi = -1/(2 pi).  Since Sigma R^2 = 3w/(4 pi) and ln R = ln(w)/2, this is -(1/3) ln(w)/w.

A second regularization, S^2 x R^(-eps), has other vertices, another pole, x1' = -23/(16 pi), other responses, and the same sum.

    python calculations/droplets/two_loop/logarithm.py          10 s
"""
import mpmath as mp
import sympy as sp


# ------------------------------------------------------------------------------------------------ first regularization: S^n with 0 < n < 2
def area(n):
    return 2 * mp.pi**((n + 1) / 2) / mp.gamma((n + 1) / 2)


def propagator(n, c, d=mp.mpf('1e-9')):
    """propagator of -Laplace - n on S^n at cos(theta) = c without the translations l = 1 (their pole is odd in the shift d of the mass)"""
    def full(M2):
        s = mp.sqrt((n - 1)**2 / 4 - M2)
        p, q = (n - 1) / 2 + s, (n - 1) / 2 - s
        return mp.gamma(p) * mp.gamma(q) / ((4 * mp.pi)**(n / 2) * mp.gamma(n / 2)) * mp.hyp2f1(p, q, n / 2, (1 + c) / 2)
    return (full(-n + d) + full(-n - d)) / 2


def coincident(n, d=mp.mpf('1e-9')):
    def g(M2):
        s = mp.sqrt((n - 1)**2 / 4 - M2)
        p, q = (n - 1) / 2 + s, (n - 1) / 2 - s
        return mp.gamma(p) * mp.gamma(q) * mp.gamma(1 - n / 2) / ((4 * mp.pi)**(n / 2) * mp.gamma(n / 2 - p) * mp.gamma(n / 2 - q))
    return (g(-n + d) + g(-n - d)) / 2


def moment(n, k, cosine=False):
    """Int G^k (cos theta) over the sphere"""
    measure = 2 * mp.pi**(n / 2) / mp.gamma(n / 2)
    return measure * mp.quad(lambda th: mp.sin(th)**(n - 1) * (mp.cos(th) if cosine else 1) * propagator(n, mp.cos(th))**k, [0, 0.02, 0.3, 1, 2, 2.9, mp.pi])


def X(n):
    """loops, collective coordinates of the translations, and the negative mode l = 0"""
    O, G0, I3 = area(n), coincident(n), moment(n, 3)
    a3, a4, D = n * (n + 2) / 12, n * (n + 2) * (2 - n) / 96, n * G0 - (n + 1) / O
    return (O * (3 * a4 * G0**2 + (1 + 2 / n) * D**2 / 8 + 3 * a3**2 * I3 - 9 * a3**2 / (2 * n) * G0**2) - (n + 1) * (n - 2) / 4 * G0 - (n + 2) * (n + 1) * (n - 2) / 8 * G0
            - (n + 1) / (8 * O) * (n * (n + 4)**2 / (n + 2) - (n - 2)**2 / n) - (n + 1)**2 * (n - 2)**2 / (8 * n * O))


def ward_identity(n):
    """a translation changes nothing: difference of the two sides of the identity between G0, the cubic vertex and the Jacobian"""
    P, G0 = (n + 1) / area(n), coincident(n)
    return n * (n + 2) / 2 * area(n) * P * moment(n, 2, True) - ((n - 2) * (n + 1) * G0 + P * ((n - 2) / n + n * (n + 4) / (n + 2)))


# ------------------------------------------------------------------------------------------- second regularization: S^2 with -eps flat directions
def second_pole():
    """x1' for L = r^2 (1 + |grad r|^2/r^2 + |d_z r|^2)^(1/2) - (2/3) r^3, r = 1 + phi.  Poles per area 4 pi:  Dz^2/(4m) - H P - 4 Q1 + Q43 with
    Q1 = Int G (d_z G)^2,  Q43 = Int [G (d_z^2 G)^2 + (d_z^2 G)(d_z G)^2/2];  G is expanded at short distance x, u = z^2/x^2"""
    e, u = sp.symbols('epsilon u', positive=True)
    m, n = -e, 2 - e
    c = sp.gamma(-e / 2) / (4 * sp.pi**(1 - e / 2))                                 # massless propagator c x^eps
    ee, Dz = -sp.Rational(7, 3) * c / (2 * (2 + e)), -sp.Rational(7, 3) / (4 * sp.pi)
    P, H = 3 / (4 * sp.pi), 1 / (2 * sp.pi * e)
    hz, hth = -Dz / (2 * m), (P - 2 * H + Dz) / 4
    assert all(sp.limit(e * q, e, 0) == 0 for q in (H + c, ee + hz, ee + c / 12 + hth))        # G is finite away from coincidence

    def product(*factors):                                                         # {(power of x, multiple of eps): polynomial in u}
        out = {(0, 0): sp.Integer(1)}
        for f in factors:
            new = {}
            for (a, i), v in out.items():
                for (b, j), w in f.items():
                    new[(a + b, i + j)] = new.get((a + b, i + j), 0) + sp.expand(v * w)
            out = new
        return out
    G = {(0, 1): c, (2, 1): c * (1 - u) / 12 + ee, (0, 0): H, (2, 0): hth * (1 - u) + hz * u}
    L = {(-2, 1): c * e * (m + (e - 2) * u), (0, 1): c * (1 - u) / 12 * e * (m + (e - 2) * u) + ee * (2 + e) * (m + e * u), (0, 0): 2 * m * hz}
    g = {(-2, 1): c * e, (0, 1): c * e * (1 - u) / 12 + ee * (2 + e), (0, 0): 2 * hz}
    measure, slope2 = {(0, 0): sp.Integer(1), (2, 0): -(1 - u) / 6}, product(g, g, {(2, 0): u})

    def average(polynomial):
        total = 0
        for (k,), v in sp.Poly(sp.expand(polynomial), u).terms():
            for i in range(k):
                v *= (m + 2 * i) / (n + 2 * i)
            total += v
        return total

    def pole(*factors):
        total = 0
        for (a, j), v in product(*factors, measure).items():
            if a == -2 and j != 1:
                total += 2 * sp.pi**(n / 2) / sp.gamma(n / 2) * sp.simplify(average(v)) / ((j - 1) * e)
        return total
    residue = lambda f: sp.simplify(sp.series(4 * sp.pi * f * e, e, 0, 1).removeO())
    Q1, Q43 = residue(pole(G, slope2)), residue(pole(G, L, L) + sp.Rational(1, 2) * pole(L, slope2))
    return sp.simplify(-4 * sp.pi * P / (2 * sp.pi) - 4 * sp.pi * Dz**2 / 4 - 4 * Q1 + Q43), Dz


def coefficient():
    """coefficient of ln(w)/w in both regularizations"""
    n = sp.symbols('n')
    b, b_chi = 1 / (4 * sp.pi), -5 / (24 * sp.pi)
    Y_K, Y_chi = n**2 * (n**2 - 1) / 2, (n + 1)**2 * (n - 1) * (n - 2) / 2
    first = 2 * (-1 / sp.pi) + b * Y_K.subs(n, 2) + b_chi * Y_chi.subs(n, 2)
    x1, Dz = second_pole()
    Y_K2 = 4 * (sp.Rational(3, 2) + 3 - sp.Rational(2, 3))                          # response at fixed length of the flat directions; Y_chi' = -3 (4 pi) Dz
    second = 2 * x1 + b * Y_K2 + b_chi * (-12 * sp.pi * Dz)
    return x1, sp.simplify(sp.Rational(2, 3) * sp.pi * first), sp.simplify(sp.Rational(2, 3) * sp.pi * second)


if __name__ == '__main__':
    mp.mp.dps = 25
    print('   n     (2-n) X(n)     Ward identity of the translations')
    for n in ('1', '1.5', '1.8', '1.9', '1.95', '1.98'):
        n = mp.mpf(n)
        print('%5s   %12s   %s' % (mp.nstr(n, 4), mp.nstr((2 - n) * X(n), 8), mp.nstr(ward_identity(n), 2)))
    print('limit -1/pi = %s;   n = 1 exactly -pi/16 = %s' % (mp.nstr(-1 / mp.pi, 8), mp.nstr(-mp.pi / 16, 8)))
    x1, first, second = coefficient()
    print('pole of the second regularization: x1 = %s' % x1)
    print('coefficient of ln(w)/w:  S^n %s,  S^2 x R^(-eps) %s' % (first, second))
