"""The critical exponents of the Ising class in d = 2, 2.25, 2.5, 2.75, 3, 3.25, and 3.5 dimensions from the critical point of hard spheres.  No quantity measured in a magnet enters.

For every pair of exponents Delta, beta there is an equation of state with the right singularities.  At its Yang-Lee edge the critical droplets are at the critical point of hard spheres.  This gives four
real equations for three unknowns, the two exponents and the barrier of a droplet (solve.py).  The number of droplets is calculated from the weight of a single one (inputs.py).

    python calculations/exponents/direct.py                1 min: d = 3
    python calculations/exponents/direct.py 2              15 s: d = 2;  2.25, 2.5, 2.75, 3.25, 3.5: 1 min each
    python calculations/exponents/direct.py --table        1 s: all results, from the stored solutions (data/exponents/solutions.jsonl)

    python calculations/exponents/direct.py 3 --orders 14:26        the orders over which the result is averaged (10 min), written to build/exponents/solutions.jsonl
    python calculations/exponents/direct.py 2 --gas none            another gas: disks, spheres (d = 3), rods, or none (droplets that ignore each other)
    python calculations/exponents/direct.py 3 --shift -0.4          number of droplets changed by the factor exp(-0.4)
    python calculations/exponents/direct.py 3 --count 2             d = 3: number of droplets counted in the Ising model, fit 1, 2, or 3 of calculations/droplets/count/fit.py
    python calculations/exponents/direct.py 3 --loops 1             d = 3: number of droplets calculated to one loop, or with 2 to two loops, instead of three
    python calculations/exponents/direct.py 3 --measured            contact of two droplets with constants measured in magnets instead of those of phi^4 theory (inputs.py): a check of the sensitivity
    python calculations/exponents/direct.py 3 --sigma 0.0757        another exponent of the Yang-Lee edge, and the constants of hard spheres that belong to it (hard_spheres.py);  0.0757: loop expansions only
    python calculations/exponents/direct.py 3 --sharp               droplets with sharp walls, contact at the distance 2R
    python calculations/exponents/direct.py --all                   all stored solutions again (1.5 h)

The third loop of the weight of a droplet has been calculated in three dimensions only.  In the other dimensions between two and 3.5 the weight contains two loops.

The orders.  The result must not depend on the order J of the polynomials.  From J = 12 on their last coefficients are small.  The largest order is the last one at which an error in the number of droplets
is amplified by less than a factor of 1.5 on the way to the edge.  The barrier at the edge grows with the dimension, |w_e| = 6, 13, and 33 for d = 2, 3, and 3.5, and low orders do not reach it.  Therefore only
the orders count at which all four equations hold within 0.1.  The result is the mean over the range.  Its errors come from errors.py.
"""
import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from calculations.dimensions import gap_exponent, hard_spheres
from calculations.exponents.inputs import DIMENSIONS, coefficients, highest, make_gas, soft_contact, spheres, values
from calculations.exponents.solve import WEIGHTS, Solver
from critical_droplets.solver.inputs import DATA, NUMBERS, barrier, low_priority, output

RANGE = {2: (12, 14), 2.25: (12, 16), 2.5: (12, 19), 2.75: (12, 23), 3: (14, 26), 3.25: (18, 27), 3.5: (26, 33)}
LOWER = {1: (12, 25), 2: (12, 26)}                                                  # d = 3 with one and with two loops
SHIFTS_TWO_LOOPS, SHIFTS_NO_EXCLUSION = (0.2, -0.2, -0.4, -0.6), (0.4, 0.6)         # d = 3
# sources of error that concern the pressure of the gas on the way to the edge, and not the number of droplets or the edge itself
GAS_LAW = ('critical activity', 'critical pressure', 'soft contact, |c_R|', 'soft contact, arg c_R', 'measured soft contact', 'measured contact distance', 'contact volume in the gas law', 'order of the gas law',
           'gradual switching')
CENTRAL = {2: 13, 2.25: 14, 2.5: 15, 2.75: 17, 3: 19, 3.25: 23, 3.5: 29}
START = {2: (1.86, 0.135, 6.2), 2.25: (1.73, 0.19, 7.), 2.5: (1.64, 0.245, 8.), 2.75: (1.59, 0.29, 10.), 3: (1.57, 0.32, 12.), 3.25: (1.54, 0.365, 19.), 3.5: (1.52, 0.405, 32.)}                         # Delta, beta, |w_e|
GASES = ('spheres of dimension d', 'disks', 'spheres', 'rods', 'none')
SHIFTS = {2: (0.05, -0.05, -0.1), 2.25: (0.05, -0.05, -0.1, -0.15), 2.5: (0.1, -0.1, -0.2, -0.3), 2.75: (0.2, -0.2, -0.4, -0.6), 3: (0.2, -0.1, -0.2, -0.4), 3.25: (0.3, -0.3, -0.6, -0.9), 3.5: (0.4, -0.4, -0.8)}
ENDS = {2: (0.3, -0.2), 2.25: (0.35, -0.3), 2.5: (0.7, -0.8), 2.75: (0.6, -0.9), 3: (1.1, -1.1), 3.25: (1.1, -1.1), 3.5: (1.1, -1.1)}                                      # further points of the curves in figure 5 of paper 2
OTHERS = {2: (('spheres', 'rods', 'none'), (12, 13, 14)), 2.5: (('spheres', 'disks', 'rods', 'none'), (15, 16)), 3: (('disks', 'rods', 'none'), (18, 19))}


def orders(d, loops=None):
    """the orders over which the result is averaged"""
    first, last = LOWER[loops] if d == 3 and loops in LOWER else RANGE[d]
    return range(first, last + 1)


def solver(d, gas=GASES[0], shift=0., count=None, loops=None, measured=False, largest=20, constants=None):
    """The four equations in d dimensions with the constants of one of the gases.  The exponents of the edge are always those of dimension d.  Droplets that ignore each other have the pressure p = Y
    and no critical point; the strength of the singularity is then left at that of hard spheres.  constants: of hard spheres, instead of the stored ones"""
    c, b, (cR, cQ) = constants or values(spheres(d)), None, soft_contact(d, measured)
    if gas in ('disks', 'spheres', 'rods'):
        other = {'disks': 2, 'spheres': 3, 'rods': 1}[gas]
        c, b = {**values(spheres(other)), 'sigma': c['sigma'], 'next_power': c['next_power']}, coefficients(other)
    elif gas == 'none':
        c['pc'], b, cR = c['Yc'], [1., 0., 0.], 1.
    return Solver(d, lambda a: make_gas(d, a, b, shift=shift, count=count, loops=loops, measured=measured), c, (cR, cQ), largest=largest)


def row(z, **case):
    """a solution as an entry of the table"""
    digits = lambda x: [digits(v) for v in x] if np.ndim(x) else float('%.9g' % x)
    polar = lambda v: digits([abs(v), np.angle(v)])
    return dict(d=z['d'], order=z['order'], **case, x=digits(z['x']), a=digits(z['a']), ratio=digits(z['ratio']), equations=digits(z['equations']), activity=polar(z['activity']), volume=polar(z['volume']),
                volume_calculated=polar(z['volume_calculated']), third=polar(z['third']), jacobian=digits(z['jacobian']), slope=digits(z['slope']))


def stored():
    """solutions by (d, gas, shift, count, loops, measured) and order"""
    table = {}
    for line in open(DATA / 'exponents' / 'solutions.jsonl', encoding='utf-8'):
        q = json.loads(line)
        table.setdefault((q['d'], q['gas'], q['shift'], q['count'], q['loops'], q['measured']), {})[q['order']] = q
    return table


def select(table, d, gas=GASES[0], shift=0., count=None, loops=None, measured=False):
    """loops: default the highest order of the calculated weight; None in the table if the droplets were counted;  measured: contact of the droplets with constants measured in magnets"""
    return table[d, gas, shift, count, loops or (None if count else highest(d)), measured]


def known(d):
    """Delta, beta, nu: exact in d = 2, conformal bootstrap otherwise"""
    beta, Delta = (NUMBERS['ising3d'][k] for k in ('beta', 'Delta')) if d == 3 else gap_exponent.known(d)
    return Delta, beta, (Delta + beta) / d


def exponents(q, d):
    """Delta, beta, nu, a of a stored solution"""
    return np.array([q['x'][0], q['x'][1], (q['x'][0] + q['x'][1]) / d, q['a']])


def errors(d, loops=None):
    """changes of Delta, beta, nu, a for every source of error (errors.py)"""
    name = '%g' % d + (', two loops' if d == 3 and loops == 2 else '')
    return {k: np.array(v) for k, v in json.loads((DATA / 'exponents' / 'errors.json').read_text(encoding='utf-8'))[name].items()}


def single_orders(table, d, loops=None):
    """Delta, beta, nu, a for every order"""
    return np.array([exponents(select(table, d, loops=loops)[J], d) for J in orders(d, loops)])


def result(table, d, loops=None):
    """mean over the orders, and total error"""
    X = single_orders(table, d, loops)
    return X.mean(0), np.sqrt(sum(v**2 for v in errors(d, loops).values()) + (np.ptp(X, 0) / 2)**2)


def covariance(table, d):
    """covariance of Delta and beta: all sources of error, and half the spread between the orders with the correlation of their scatter"""
    changes, X = np.array([v[:2] for v in errors(d).values()]), single_orders(table, d)[:, :2]
    half = np.ptp(X, 0) / 2
    return changes.T @ changes + np.corrcoef(X.T) * np.outer(half, half)


def deviation(table, d):
    """largest deviation of Delta, beta, nu from the known values in units of the error, and chi^2 of Delta and beta"""
    x, e = result(table, d)
    delta = x[:2] - known(d)[:2]
    return np.max(np.abs(x[:3] - known(d)) / e[:3]), delta @ np.linalg.solve(covariance(table, d), delta)


def at_known(q, d, a):
    """the four numbers at the known exponents and the barrier a, from the derivatives at the solution q"""
    dx = np.append(np.subtract(known(d)[:2], q['x'][:2]), 0.)
    dx[2] = (np.log(a / q['a']) - np.dot(q['slope'][:2], dx[:2])) / q['slope'][2]
    return np.array(q['equations']) + np.array(q['jacobian']) @ dx


def bracket(x, error, digits=4):
    return '%.*f(%.0f)' % (digits, x, error * 10**digits)


def curve(table, d, loops=None):
    """The number of droplets left open: beta, nu, a, ln(change of the number) on the curve of solutions at the known Delta.  The errors are the parts of all errors across the curve"""
    J, D0, shifts = CENTRAL[d], known(d)[0], SHIFTS_TWO_LOOPS if d == 3 and loops == 2 else SHIFTS[d]
    points = {s: select(table, d, shift=s, loops=loops)[J] for s in (0., *shifts)}
    s, X = np.array(list(points)), np.array([exponents(q, d) for q in points.values()])
    fit = lambda y: np.polyfit(X[:, 0] - D0, y, 3)
    beta, slope = fit(X[:, 1]), np.polyval(np.polyder(fit(X[:, 1])), X[:, 0].mean() - D0)
    single = single_orders(table, d, loops)
    across = single[:, 1] - np.polyval(beta, single[:, 0] - D0)
    error = np.sqrt(sum((v[1] - slope * v[0])**2 for v in errors(d, loops).values()) + (np.ptp(across) / 2)**2)
    value = beta[-1] + across.mean()
    volume = np.array([np.log(q['volume'][0]) + 1j * q['volume'][1] for q in points.values()])
    return dict(slope=slope, beta=value, error=error, nu=(D0 + value) / d, nu_error=error / d, a=np.exp(fit(np.log(X[:, 3]))[-1]), shift=fit(s)[-1], response=np.polyfit(s, X[:, 0], min(3, len(s) - 1))[-2],
                volume=(np.exp(fit(volume.real)[-1]), fit(volume.imag)[-1]))


def at_barrier(table, a, error, gas=GASES[0]):
    """d = 3, the number of droplets left open and the barrier given: Delta, beta, nu, and ln(required number/calculated number) on the curve of solutions;  errors.
    The error of the last one does not contain that of the calculated number"""
    J, spheres_ = CENTRAL[3], gas == GASES[0]
    shifts = (0., *(SHIFTS[3] if spheres_ else SHIFTS_NO_EXCLUSION))
    X = np.array([[*exponents(q, 3), s] for s, q in ((s, select(table, 3, gas, s)[J]) for s in shifts)])
    fits = [np.polyfit(np.log(X[:, 3] / a), X[:, k], min(3, len(X) - 1)) for k in (0, 1, 2, 4)]
    central = exponents(select(table, 3)[J], 3)                                     # the solution to which the errors belong
    slope = np.array([np.polyval(np.polyder(f), np.log(central[3] / a)) for f in fits])
    changes = [np.append(v[:3], 0.) - slope * v[3] / central[3] for k, v in errors(3).items() if k != 'number of droplets' and (spheres_ or k not in GAS_LAW)] + [np.array([f[-2] for f in fits]) * error / a]
    number, single = errors(3)['number of droplets'], single_orders(table, 3)
    changes.append(np.append(number[:3] - slope[:3] * number[3] / central[3], 0.))
    changes.append(np.ptp(np.append(single[:, :3], 0 * single[:, :1], 1) - slope * np.log(single[:, 3:] / central[3]), 0) / 2)
    return np.array([f[-1] for f in fits]), np.sqrt(np.sum(np.square(changes), 0))


def stiffness(table, d):
    """changes of Delta and beta for errors of 0.02 in all four equations, added in quadrature, and largest changes over the orders if |Q| = 1 is left out"""
    q = select(table, d)[CENTRAL[d]]
    inverse, use = np.linalg.pinv(np.array(q['jacobian']) * WEIGHTS[:, None]) * WEIGHTS, [0, 1, 3]
    left_out = [np.linalg.solve(np.array(q['jacobian'])[use], np.array(q['equations'])[use])[:2] for q in (select(table, d)[J] for J in orders(d))]
    return 0.02 * np.sqrt((inverse[:2]**2).sum(1)), np.abs(left_out).max(0)


def strength_alone(table, d):
    """The ratio Q does not contain the number of droplets.  beta at the known Delta from |Q| = 1 and arg Q = 0 alone, with beta and |w_e| as the unknowns (linear step from the stored solutions):
    mean over the three largest orders, and half their spread"""
    out = []
    for J in list(orders(d))[-3:]:
        q = select(table, d)[J]
        M, f, x = np.array(q['jacobian'])[2:], np.array(q['equations'])[2:], q['x']
        out.append(x[1] - np.linalg.solve(M[:, 1:], f + M[:, 0] * (known(d)[0] - x[0]))[0])
    return np.mean(out), np.ptp(out) / 2


def strength(table, d):
    """A_p/[Gamma(-1-sigma) p_c] as a result: |Q| = 1 is left out, and the other three equations fix the three unknowns (linear step from the stored solutions)"""
    out = []
    for J in orders(d):
        q = select(table, d)[J]
        M, f, use = np.array(q['jacobian']), np.array(q['equations']), [0, 1, 3]
        out.append(values(spheres(d))['strength'] * np.exp(f[2] - M[2] @ np.linalg.solve(M[use], f[use])))
    return np.mean(out), np.ptp(out) / 2


def show_table():
    table, polar = stored(), lambda q: '%.2f exp(%+.2f i)' % tuple(q)
    mean = lambda q, k: (lambda z: (abs(z), np.angle(z)))(np.mean([v[k][0] * np.exp(1j * v[k][1]) for v in q]))
    print('EXPONENTS: mean over the orders, total error, largest residual of the four equations over all orders;  known: exact in d = 2, conformal bootstrap otherwise\n'
          '  d      orders     Delta        beta         nu           barrier a    |w_e|    ln|R|  arg R  ln|Q|  arg Q     known Delta   beta     nu')
    for d in DIMENSIONS:
        x, e = result(table, d)
        q = [select(table, d)[J] for J in orders(d)]
        print('  %-5g  %d to %d   %-12s %-12s %-12s %-12s %-5.1f    %s     %.4f        %.4f   %.4f' % (d, *RANGE[d], *map(bracket, x, e), np.exp(np.mean([v['x'][2] for v in q])), '  '.join('%.3f' % v for v in np.abs([v['equations'] for v in q]).max(0)), *known(d)))
    print('   barrier known from interface tension and spontaneous magnetization: %.4f in d = 2, %s in d = 3' % (NUMBERS['ising2d']['a'], bracket(*barrier())))
    single, best = {d: single_orders(table, d) for d in DIMENSIONS}, [min(np.abs(select(table, d)[J]['equations']).max() for J in orders(d)) for d in DIMENSIONS]
    errors_off, chi2 = np.transpose([deviation(table, d) for d in DIMENSIONS])
    print('   largest deviation from the known values %.1f errors;  chi^2 of the fourteen exponents Delta and beta %.1f, with their correlation;  misfit of the equations at the best order at most %.3f' % (max(errors_off), sum(chi2), max(best)))
    print('   changes over the orders: at most %.4f, Delta in d = 3 %.4f' % (max(np.ptp(v[:, :3], 0).max() for v in single.values()), np.ptp(single[3][:, 0])))
    F = np.array([at_known(select(table, 3)[J], 3, barrier()[0]) for J in orders(3)])
    ratios = np.exp(F[:, ::2] + 1j * F[:, 1::2])
    print('   d = 3, known exponents and measured barrier, nothing adjusted: R = %.3f exp(%+.3f i), Q = %.3f exp(%+.3f i), mean over the orders, which scatter by %.2f and %.2f;  largest of the four numbers %.3f' % (
        *np.stack([abs(ratios.mean(0)), np.angle(ratios.mean(0))], 1).ravel(), *np.ptp(abs(ratios), 0) / 2, abs(F.mean(0)).max()))
    print('\nNUMBER OF DROPLETS LEFT OPEN: the equations give a curve beta(Delta).  Read at the known Delta;  last column: change of Delta if the number is halved\n  d      slope    beta         known    difference   nu           known    a        change of ln(number)   half')
    largest = [0., 0.]
    for d in DIMENSIONS:
        c, k = curve(table, d), known(d)
        largest = [max(largest[0], abs(c['beta'] - k[1])), max(largest[1], abs(c['nu'] - k[2]))]
        print('  %-5g %+.2f    %-12s %.4f   %+.4f      %-12s %.4f   %.4f   %-22s %.4f' % (d, c['slope'], bracket(c['beta'], c['error']), k[1], c['beta'] - k[1], bracket(c['nu'], c['nu_error']), k[2], c['a'], '%+.2f' % c['shift'] if abs(c['response']) > 0.002 else 'not determined', -c['response'] * np.log(2)))
    print('   largest differences to the known values: beta %.4f, nu %.4f' % tuple(largest))
    c = curve(table, 3, 2)
    print('   d = 3 with two loops: beta %s, nu %s, a %.4f, change %+.2f' % (bracket(c['beta'], c['error']), bracket(c['nu'], c['nu_error']), c['a'], c['shift']))
    print('   contact volume at the known point, d = 3: %s' % polar(curve(table, 3)['volume']))
    print('\nSTRENGTH OF THE SINGULARITY ALONE, |Q| = 1 and arg Q = 0: beta at the known Delta, three largest orders\n  d      beta        known    difference')
    for d in DIMENSIONS:
        x, k = strength_alone(table, d)[0], known(d)[1]
        print('  %-5g  %.4f      %.4f   %+.4f' % (d, x, k, x - k))
    print('   largest difference %.4f' % max(abs(strength_alone(table, d)[0] - known(d)[1]) for d in DIMENSIONS))
    print('\nDISKS, SPHERES, AND OTHER GASES: exponents, equations ln|R|, arg R, ln|Q|, arg Q, activity at the edge divided by the critical one\n  d     gas        order  Delta    beta     equations                          Y/Y_c')
    for d, (gases, chosen) in OTHERS.items():
        for gas in GASES[:1] * (d in (2, 3)) + gases:
            for J in chosen:
                q, name = select(table, d, gas)[J], gas if gas in gases else {2: 'disks', 3: 'spheres'}[d]
                print('  %-5g %-9s  %d     %.4f   %.4f   %s     %s' % (d, name, J, q['x'][0], q['x'][1], '  '.join('%+.3f' % v for v in q['equations']), polar(q['activity'])))
    print('\nINFORMATION ON THE DROPLETS, d = 3\n                      Delta        beta         nu           a')
    print('  one loop            %-12.4f %-12.4f %-12.4f %.3f' % tuple(single_orders(table, 3, 1).mean(0)))
    for loops, name in ((2, 'two loops'), (None, 'three loops')):
        x, e = result(table, 3, loops)
        print('  %-19s %-12s %-12s %-12s %s' % (name, *map(bracket, x[:3], e[:3]), bracket(x[3], e[3], 3)))
    x, e = at_barrier(table, *barrier())
    print('  measured barrier    %-12s %-12s %-12s %s' % (*map(bracket, x[:3], e[:3]), bracket(*barrier())))
    print('  number of droplets that the equations require with this barrier, divided by the calculated number\n     hard spheres exp[%+.2f(%.0f)] = %.2f' % (x[3], 100 * e[3], np.exp(x[3])), end='')
    x, e = at_barrier(table, *barrier(), 'none')
    print(',   droplets without exclusion exp[%+.2f(%.0f)] = %.2f, with Delta = %.4f, beta = %.4f' % (x[3], 100 * e[3], np.exp(x[3]), *x[:2]))
    print('  counted in the Ising model, three fits of the count (calculations/droplets/count/fit.py)\n  fit  order  Delta    beta     nu       a        equations')
    counted = []
    for n in (1, 2, 3):
        for J in (18, 20, 22):
            q = select(table, 3, count=n)[J]
            counted.append(exponents(q, 3))
            print('  %d    %d     %.4f   %.4f   %.4f   %.4f   %s' % (n, J, *counted[-1], '  '.join('%+.3f' % v for v in q['equations'])))
    counted = np.array(counted)
    print('   mean and half the spread: Delta = %s, beta = %s, nu = %s, a = %s' % tuple(bracket(m, s) for m, s in zip(counted.mean(0), np.ptp(counted, 0) / 2)))
    print('\nCHECKS that the equations do not use\n  d      third relation at the edge   contact volume: required      calculated               strength: required   hard spheres')
    for d in DIMENSIONS:
        q = [select(table, d)[J] for J in orders(d)]
        print('  %-5g  %-26s   %-26s    %-22s   %-12s         %.3f' % (d, polar(mean(q, 'third')), polar(mean(q, 'volume')), polar(mean(q, 'volume_calculated')), bracket(*strength(table, d), 2), values(spheres(d))['strength']))
    print('   hard rods have the strength %.3f' % values(spheres(1))['strength'])
    print('\nHOW THE EQUATIONS FIX THE EXPONENTS: changes of Delta and beta\n  d      errors of 0.02 in all four equations     |Q| = 1 left out')
    for d in DIMENSIONS:
        print('  %-5g  %.4f  %.4f                           %.4f  %.4f' % (d, *np.concatenate(stiffness(table, d))))
    print('\nCONTACT OF TWO DROPLETS WITH CONSTANTS MEASURED IN MAGNETS instead of those of phi^4 theory: changes of the solution\n  d      order   Delta     beta      nu        a')
    for d in DIMENSIONS[1:]:
        q, z = (exponents(select(table, d, measured=m)[CENTRAL[d]], d) for m in (True, False))
        print('  %-5g  %d      %+.4f   %+.4f   %+.4f   %+.4f' % (d, CENTRAL[d], *(q - z)))


def start(table, d, gas, shift, *_):
    """start of the iteration;  for a large change of the number of droplets the curve through the stored solutions, continued"""
    if abs(shift) < 1:
        return START[d]
    s = (0., *SHIFTS[d])
    x = [np.polyval(np.polyfit(s, v, 2), shift) for v in np.transpose([select(table, d, gas, k)[CENTRAL[d]]['x'] for k in s])]
    return x[0], x[1], np.exp(x[2])


def run(cases):
    """solves for a list of (d, gas, shift, count, loops, measured, orders) and writes the solutions;  loops: None if the droplets were counted"""
    low_priority()
    table, worst = stored() if (DATA / 'exponents' / 'solutions.jsonl').exists() else {}, 0
    with open(output('exponents/solutions.jsonl'), 'w', encoding='utf-8', newline='\n') as f:
        for *case, chosen in cases:
            d, gas, shift, count, loops, measured = case
            s, x, jacobian = solver(*case, largest=max(chosen)), start(table, *case), None
            for J in chosen:
                began = time.time()
                z = s.solve(J, x, jacobian)
                x, jacobian = (z['Delta'], z['beta'], z['W']), (z['jacobian'], z['slope'])
                q, old = row(z, gas=gas, shift=shift, count=count, loops=loops, measured=measured), table.get(tuple(case), {}).get(J)
                f.write(json.dumps(q) + '\n')
                f.flush()
                change = max(abs(np.array(q['x'][:2]) - old['x'][:2])) if old else np.nan
                worst = np.nanmax([worst, change])
                print('d = %-4g order %2d  %-22s shift %+.2f%s   Delta = %.4f  beta = %.4f  nu = %.4f  a = %.4f   equations %s   difference to the stored solution %.0e   (%.0f s)' % (
                    d, J, gas, shift, '  count %d' % count if count else '  loops %d' % loops if loops != highest(d) else '  measured contact' if measured else '', *exponents(q, d), ' '.join('%+.3f' % v for v in q['equations']), change, time.time() - began), flush=True)
    print('largest difference to the stored solutions %.0e' % worst)


def other_edge(d, sigma):
    """solution of the central order for another exponent of the Yang-Lee edge"""
    (Yc, pc, strength, kappa), _, sigma, theta = hard_spheres.critical_point(d, sigma)
    old, q = values(spheres(d)), select(stored(), d)[CENTRAL[d]]
    z = solver(d, largest=CENTRAL[d], constants=dict(Yc=Yc, pc=pc, strength=strength, kappa=kappa, sigma=sigma, next_power=sigma + theta)).solve(CENTRAL[d], (*q['x'][:2], np.exp(q['x'][2])))
    print('d = %g, order %d, sigma = %.4f instead of %.4f: Y_c = %.5f, p_c = %.5f, strength %.4f instead of %.5f, %.5f, %.4f' % (d, CENTRAL[d], sigma, old['sigma'], Yc, pc, strength, *(old[k] for k in ('Yc', 'pc', 'strength'))))
    show_change(z, q, d)


def sharp_walls(d):
    """solution of the central order for droplets with sharp walls, which touch at the distance 2R"""
    q, c = select(stored(), d)[CENTRAL[d]], values(spheres(d))
    s = Solver(d, lambda a: make_gas(d, a, sharp=True), c, soft_contact(3), largest=CENTRAL[d])
    print('d = %g, order %d, sharp walls, contact distance 2R' % (d, CENTRAL[d]))
    show_change(s.solve(CENTRAL[d], (*q['x'][:2], np.exp(q['x'][2]))), q, d)


def show_change(z, q, d):
    """a new solution z, and its difference to the stored one q"""
    x = exponents(row(z), d)
    print('   Delta = %.4f, beta = %.4f, nu = %.4f, a = %.4f;   changes %+.4f, %+.4f, %+.4f, %+.4f' % (*x, *(x - exponents(q, d))))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('d', type=float, nargs='?', default=3)
    p.add_argument('--orders')
    p.add_argument('--gas', default=GASES[0], choices=GASES)
    p.add_argument('--shift', type=float, default=0.)
    p.add_argument('--count', type=int, choices=(1, 2, 3))
    p.add_argument('--loops', type=int, choices=(1, 2, 3))
    p.add_argument('--measured', action='store_true')
    p.add_argument('--sigma', type=float)
    p.add_argument('--sharp', action='store_true')
    p.add_argument('--table', action='store_true')
    p.add_argument('--all', action='store_true')
    a = p.parse_args()
    d = int(a.d) if a.d == int(a.d) else a.d
    if a.table:
        return show_table()
    if a.all:
        outward = lambda d, loops=None: sorted(orders(d, loops), key=lambda J: (J < CENTRAL[d], abs(J - CENTRAL[d])))
        cases = [(d, GASES[0], 0., None, highest(d), False, outward(d)) for d in DIMENSIONS] + [(3, GASES[0], 0., None, n, False, outward(3, n)) for n in (1, 2)]
        cases += [(d, GASES[0], s, None, highest(d), False, [CENTRAL[d]]) for d in DIMENSIONS for s in (*SHIFTS[d], *ENDS.get(d, ()))] + [(3, GASES[0], s, None, 2, False, [CENTRAL[3]]) for s in SHIFTS_TWO_LOOPS]
        cases += [(d, gas, 0., None, highest(d), False, chosen) for d, (gases, chosen) in OTHERS.items() for gas in gases] + [(3, 'none', s, None, 3, False, [CENTRAL[3]]) for s in SHIFTS_NO_EXCLUSION]
        return run(cases + [(3, GASES[0], 0., n, None, False, (18, 20, 22)) for n in (1, 2, 3)] + [(d, GASES[0], 0., None, highest(d), True, [CENTRAL[d]]) for d in DIMENSIONS[1:]])
    if a.sigma:
        return other_edge(d, a.sigma)
    if a.sharp:
        return sharp_walls(d)
    if a.loops == 3 and d != 3:
        p.error('the third loop has been calculated for d = 3 only')
    if a.orders or a.gas != GASES[0] or a.shift or a.count or a.measured or a.loops not in (None, highest(d)):
        case = d, a.gas, a.shift, a.count, None if a.count else a.loops or highest(d), a.measured
        known_orders = sorted(stored().get(case, [CENTRAL[d]]))
        middle = CENTRAL[d] if CENTRAL[d] in known_orders else known_orders[len(known_orders) // 2]
        first, last = map(int, a.orders.split(':')) if a.orders else (middle, middle)
        return run([(*case, range(first, last + 1))])
    J, start = CENTRAL[d], time.time()
    z = solver(d, largest=J).solve(J, START[d])
    x, (m, e), k = exponents(row(z), d), result(stored(), d), known(d)
    print('d = %g, order %d, start at Delta = %.2f, beta = %.3f: %d steps, %.0f s' % (d, J, *START[d][:2], z['steps'], time.time() - start))
    print('                                               this solution   mean over the orders %d to %d   known' % RANGE[d])
    for name, value, mean, error, exact in zip(('gap exponent Delta', 'exponent beta of the magnetization', 'nu = (Delta + beta)/d', 'universal barrier a of a droplet'), x, m, e, (*k, {2: NUMBERS['ising2d']['a'], 3: barrier()[0]}.get(d))):
        print('   %-42s  %.4f          %-14s                %s' % (name, value, bracket(mean, error), '%.4f' % exact if exact else '-'))
    print('   equations at the edge: ln|R| = %+.4f, arg R = %+.4f, ln|Q| = %+.4f, arg Q = %+.4f;  misfit %.2f' % (*z['equations'], np.sum((z['equations'] * WEIGHTS)**2)))
    print('   difference to the stored solution %.0e' % np.abs(x - exponents(select(stored(), d)[J], d)).max())


if __name__ == '__main__':
    main()
