"""Critical equations of state for which m(theta) is elementary (t = c rho (1 - theta^2), h = rho^Delta theta, M = rho^beta m(theta)).

Each line is inserted into its equation of state symbolically.  The last one is checked numerically against the first order of the epsilon expansion of the
parametric form with N = 1:  h/M^delta as a function of t/M^(1/beta).

    python calculations/equation_of_state/solved_cases.py          2 s
"""
import sympy as sp

theta, rho = sp.symbols('theta rho', positive=True)
gamma, e = sp.symbols('gamma epsilon', positive=True)


def check(name, equation, beta, Delta, m, c=1, field=1):
    """equation(t, h, M) = 0;  field: constant factor of h in the units of the equation"""
    t, h, M = c * rho * (1 - theta**2), field * rho**Delta * theta, rho**beta * m
    residual = sp.simplify(sp.powsimp(sp.expand_power_base(equation(t, h, M), force=True), force=True))
    print('%-44s beta = %-5s Delta = %-12s m = %-22s %s' % (name, beta, Delta, m, 'ok' if residual == 0 else 'residual %s' % residual))
    return residual == 0


if __name__ == '__main__':
    half = sp.Rational(1, 2)
    check('Landau theory, Bethe lattice', lambda t, h, M: M * (t + M**2) - h, half, sp.Rational(3, 2), theta)
    check('spherical model, gamma = 2/(d-2)', lambda t, h, M: M * (t + M**2)**gamma - h, half, gamma + half, theta)
    check('Ising model on random planar surfaces', lambda t, h, M: M * (t + M**2)**2 - h, half, sp.Rational(5, 2), theta)
    check('Ising chain, scaling limit', lambda t, h, M: M**2 * (h**2 + t**2) - h**2, 0, 1, 2 * theta / (1 + theta**2), field=2)
    # first order in epsilon: beta = 1/2 - e/6, Delta = 3/2, m = theta (1 + 2 theta^2)^(beta - 1/2).  The function must be regular at coexistence and at t = 0 to this order:
    # with M = |t|^beta (1 + e g(x)) the correction g solves the known equation  h = M (t + M^2) + (e/6)[(t + 3 M^2) M ln(t + 3 M^2) + const]
    t, M = 1 - theta**2, theta * (1 + 2 * theta**2)**(-e / 6)
    one_loop = lambda t, M: M * (t + M**2) + e / 6 * (t + 3 * M**2) * M * sp.log(t + 3 * M**2)
    first = sp.simplify(sp.series(one_loop(t, M) - theta, e, 0, 2).removeO().coeff(e, 1))
    # what is left may only be absorbed in the scales of t and h:  a M t + b M^3
    a, b = sp.symbols('a b')
    remainder = sp.expand(first.subs(sp.log(2 * theta**2 + 1), sp.log(1 + 2 * theta**2)))
    left = sp.simplify(remainder - (a * theta * (1 - theta**2) + b * theta**3))
    solution = sp.solve([sp.simplify(left.subs(theta, v)) for v in (sp.Rational(1, 2), sp.Rational(3, 2))], (a, b), dict=True)
    ok = bool(solution) and sp.simplify(left.subs(solution[0])) == 0
    print('%-44s beta = 1/2 - e/6, Delta = 3/2, m = theta (1+2 theta^2)^(beta-1/2)      %s' % ('first order in e = 4 - d, one component', 'ok' if ok else 'residual %s' % left))
