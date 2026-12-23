"""Runs the calculations and compares the results with the values printed in the papers (data/numbers.toml, sections [paper.*]).

    python reproduce.py                 quick mode: all papers, about 15 min on one core
    python reproduce.py --paper 3       the same for one paper
    python reproduce.py --full          also the long calculations, about 2 h with -j 3, up to 3 GB of memory for one program
    python reproduce.py --figures       draws all figures, about 2 min;  with --paper N those of one paper

    -j 3           number of processes: programs at the same time, or processes of one program if it can use several
    --only WORD    only programs whose command contains WORD
    --list         prints the commands

Everything is written to build/: results by topic, the text printed by each program in build/logs/, the figures in build/papers/.  The other files stay unchanged.
"""
import argparse
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

from critical_droplets.solver.inputs import BUILD, NUMBERS, PAPER, ROOT

FLOAT = r'([-+]?\d+\.?\d*(?:[eE][-+]?\d+)?)'
P = PAPER


def number(label, pattern, expected, tolerance=None):
    """the number at the place of # in the pattern agrees with the expected value; expected = (value, error) or value with tolerance"""
    value, error = expected if isinstance(expected, (list, tuple)) else (expected, tolerance)
    error = tolerance if tolerance is not None else error

    def check(text):
        m = re.search(pattern.replace('#', FLOAT), text, re.S)
        if not m:
            return False, '%s: not found' % label
        x = float(m.group(1))
        return abs(x - value) <= error * (1 + 1e-9), '%s %.7g (%.7g +- %.2g)' % (label, x, value, error)
    return check


def below(label, pattern, limit):
    def check(text):
        found = [float(x) for x in re.findall(pattern.replace('#', FLOAT), text)]
        return bool(found) and max(found) <= limit, '%s %.2g (at most %.2g)' % (label, max(found, default=float('nan')), limit)
    return check


def same(label, pattern, tolerance):
    """two numbers in the output agree, for every match of the pattern"""
    def check(text):
        found = [(float(x), float(y)) for x, y in re.findall(pattern.replace('#', FLOAT), text)]
        worst = max((abs(x - y) for x, y in found), default=float('nan'))
        return bool(found) and worst <= tolerance, '%s: %d values, largest difference %.0e' % (label, len(found), worst)
    return check


def says(label, phrase, times=1):
    return lambda text: (text.count(phrase) >= times, label)


def column(k):
    return r'\s+' + r'\S+\s+' * k + '#'


r3, e, v, m, q, one, b, f, t = P['ratios'], P['edge_tests'], P['contact']['volume_d3'], P['mesons'], P['hard_cubes'], P['one_line'], P['hard_bodies'], P['false_vacuum'], P['three_loops']
x = P['exponents']
ratios = [('U2', 'Rchi', 'chi_max', 'v3', 'R4m', 'A_ratio', 'z_edge'), ('R4p', 'r6', 'Rc', 'q1', 'q2', 'z_max', 'z_hat')]
series = [('hard %s: %s' % (name, k), name, key + d, k) for name, d in (('disks', '_d2'), ('spheres', '_d3')) for k, key in (('Y_c', 'Yc'), ('p_c', 'pc'), ('A_p', 'Ap'))]
PRESSURE = [number('d = %d, edge: %s' % (d, name), r'\nd = %d, edge:  ' % d + pattern, P['pressure']['d%d' % d][k], s[d - 2]) for d in (2, 3) for k, (name, pattern, s) in enumerate((
    ('Y/Y_c', r'Y/Y_c = #', (6e-4, 0.01)), ('phase', r'Y/Y_c = \S+ exp\(#', (6e-4, 0.005)), ('p/p_c', r'.*?p/p_c = #', (6e-4, 0.01)), ('phase', r'.*?p/p_c = \S+ exp\(#', (6e-4, 0.005))))]
PRESSURE += [below('d = %d: difference to hard %s before the edge, per cent' % (d, name), r'hard %s before the edge #' % name, P['pressure']['largest_difference'][d - 2]) for d, name in ((2, 'disks'), (3, 'spheres'))]
PRESSURE += [number('contact volume that the pressure requires, d = 3: %s' % name, r'at the edge: ' + pattern, x['volume'][k], tolerance) for k, (name, pattern, tolerance) in enumerate((('modulus', '#', 0.03), ('phase', r'\S+ exp\(#', 0.015)))]
PRESSURE += [number('no exclusion, d = %d' % d, r'\nd = %d, edge:.*?at Y = Y_c: #' % d, P['pressure']['no_exclusion'][d - 2], 6e-4) for d in (2, 3)]

# papers that use the program, command (in calculations/ or, with ./, in the root), comparisons
QUICK = [
    ('12', './one_line.py --more', [number('two dimensions, sharp walls: Delta', r'hard disks +#', one['Delta_d2'], 5e-4), number('finite droplets', r'hard disks +\S+ +#', one['finite_d2'], 6e-4),
                                    number('three dimensions, sharp walls: Delta', r'hard spheres +#', one['Delta_d3'], 5e-4), number('finite droplets', r'hard spheres +\S+ +#', one['finite_d3'][0], 6e-4), number('error', 'total error #', one['finite_d3'][1], 5e-4),
                                    *(number('d = %d, finite weight and sharp walls' % d, name + '.*?   finite weight +#', one['weight_d%d' % d], 6e-4) for d, name in ((2, 'two dimensions, sharp'), (3, 'three dimensions, C ='))),
                                    number('contact distance with measured constants', 'measured in magnets +#', one['measured_d3'], 6e-4)]),
    # ------------------------------------------------------------------------------------------------------------------- the package
    ('12', './critical_droplets/equation_of_state.py -0.5 0.02', [number('magnetization(-0.5, 0.02)', 'M = #', 0.813085, 1e-6), number('susceptibility(-0.5, 0.02)', 'dM/dh = #', 0.735688, 1e-6)]),
    ('12', './critical_droplets/hard_spheres.py', [number(label, r'hard %s.*?%s = #' % (name, k), NUMBERS['hard_spheres'][key][0], 1e-9) for label, name, key, k in series]),
    ('12', './critical_droplets/droplet.py', [number('decay_rate at y = 0.08, units of M_0^2/chi', r'0\.080 +\S+ +\S+ +#', 6.91e-6, 1e-8)]
     + [number('weight of a droplet at w = 13, %s' % name, r'three loops\n.*?\n +13 +' + r'\S+ +' * k + '#', x, 0.051) for k, (name, x) in enumerate((('one loop', 18.6), ('two loops', 13.2), ('three loops', 10.4)))]),
    ('12', 'equation_of_state/metric_factors.py', [below('lattice model against the formula: magnetization, per cent', r'in per cent: M #', 0.5), below('susceptibility, per cent', 'dM/dh #\n', 1.2)]),
    # ------------------------------------------------------------------------------------------------------------------- exponents
    ('12', 'exponents/direct.py --table', [number('d = %g: %s' % (d, name), r'EXPONENTS:.*?\n +%s +\d+ to \d+ +' % re.escape('%g' % d) + r'\S+ +' * i + r'#\(', x[name][k], {'beta': 2.01e-4, 'a': 5.1e-4}.get(name, 1.01e-4)) for k, d in enumerate(x['d']) for i, name in enumerate(('Delta', 'beta', 'nu', 'a'))]
     + [number('d = %g: beta at the known Delta' % d, r'LEFT OPEN:.*?\n +%s +\S+ +#\(' % re.escape('%g' % d), x['curve_beta'][k], 1.01e-4) for k, d in enumerate(x['d'])]
     + [number('d = %g: its error, in units of 0.0001' % d, r'LEFT OPEN:.*?\n +%s +\S+ +\d\.\d+\(#\)' % re.escape('%g' % d), x['curve_error'][k] * 1e4, 1.01) for k, d in enumerate(x['d'])]
     + [number('d = %g: change of ln(number)' % d, r'LEFT OPEN:.*?\n +%s +\S+ +\S+ +\S+ +\S+ +\S+ +\S+ +\S+ +#' % re.escape('%g' % d), v, 0.0101) for d, v in zip(x['d'], x['change'])] + [below('largest difference to the known value of beta', 'known values: beta #', 0.002), below('of nu', r'known values: beta \S+ nu #', 0.0006)]
     + [below('strength of the singularity alone, largest difference to the known beta', r'STRENGTH OF THE SINGULARITY ALONE.*?\n   largest difference #'.replace('.*?', r'[\s\S]*?'), 0.0024), number('barrier of a droplet', r'three loops +\S+ +\S+ +\S+ +#', NUMBERS['paper']['barrier']['a'][0], 0.011)]
     + [number('d = %g: change of Delta by a factor of two in the number' % d, r'LEFT OPEN:.*?\n +%s [^\n]*? #\n' % re.escape('%g' % d), v, s) for d, v, s in ((2, 0.05, 0.005), (3, 0.008, 0.0005), (3.5, 0.0006, 1.1e-4))]
     + [number('d = 2, disks: activity at the edge', r'\n  2 +disks +13 [^\n]*? # exp', 0.98, 0.01)]
     + [number('d = %g: strength of the singularity' % d, r'CHECKS.*?\n +%s +\S+ exp\(\S+ i\) +\S+ exp\(\S+ i\) +\S+ exp\(\S+ i\) +#' % re.escape('%g' % d), x['strength'][k], 0.0101) for k, d in enumerate(x['d'])]
     + [number('d = %g: third relation' % d, r'CHECKS.*?\n +%s +#' % re.escape('%g' % d), 1, 0.041) for d in x['d']]
     + [number('d = 3: contact volume at the known point, %s' % name, 'contact volume at the known point, d = 3: ' + pattern, x['volume'][k], tolerance) for k, (name, pattern, tolerance) in enumerate((('modulus', '#', 0.1), ('phase', r'\S+ exp\(#', 0.03)))]
     + [number('largest deviation from the known values, in errors', 'known values # errors', x['deviation'][0], 0.101), number('chi^2 of the fourteen exponents', 'fourteen exponents Delta and beta #', x['deviation'][1], 0.51), below('misfit of the equations at the best order', 'best order at most #', 0.02)]
     + [number('changes over the orders', 'over the orders: at most #', x['spread'][0], 6e-4), number('Delta in d = 3', 'Delta in d = 3 #', x['spread'][1], 1.01e-4)]
     + [number('d = 3, known exponents and barrier: %s' % name, r'nothing adjusted: ' + pattern, v, 0.0101) for name, pattern, v in zip(('|R|', 'arg R', '|Q|', 'arg Q'), (r'R = #', r'R = \S+ exp\(#', r'.*?Q = #', r'.*?Q = \S+ exp\(#'), x['at_known'])]
     + [number('scatter of the orders, %s' % name, 'which scatter by ' + pattern, v, 0.0101) for name, pattern, v in zip(('R', 'Q'), ('#', r'\S+ and #'), x['at_known_scatter'])] + [below('the four numbers', 'largest of the four numbers #', 0.05)]
     + [number('contact with constants measured in magnets, d = 3: change of %s' % name, r'CONTACT OF TWO DROPLETS.*?\n +3 +19 +' + r'\S+ +' * k + '#', v, 2.01e-4) for k, (name, v) in enumerate(zip(('Delta', 'beta'), x['measured_contact']))]
     + [number('one loop: %s' % name, r'one loop +' + r'\S+ +' * k + '#', x['one_loop'][k], 1.01e-4) for k, name in enumerate(('Delta', 'beta', 'nu'))]
     + [number('two loops: %s' % name, r'two loops +' + r'\S+ +' * k + r'#\(', x['two_loops'][k], 1.01e-4) for k, name in enumerate(('Delta', 'beta', 'nu'))]
     + [number('measured barrier: %s' % name, r'measured barrier +' + r'\S+ +' * k + r'#\(', x['measured_barrier'][name][0], 1.01e-4) for k, name in enumerate(('Delta', 'beta', 'nu'))]
     + [number('droplets counted: %s' % name, r'half the spread:.*?%s = #\(' % name, *x['counted'][name]) for name in ('Delta', 'beta', 'nu')]
     + [number('number of droplets required with the measured barrier, hard spheres', r'hard spheres exp\[\S+ = #,', *x['required_number']['spheres']), number('without exclusion', r'without exclusion exp\[\S+ = #,', *x['required_number']['none'])]
     + [number('d = 3, no exclusion: Delta', r'\n  3 +none +18 +#', x['no_exclusion'], 0.0011)]
     + [number('d = 2, %s: Delta' % gas, r'\n  2 +%s +12 +#' % gas, v, 0.0051) for gas, v in x['other_gases'].items()]),
    ('12', 'exponents/direct.py 2', [below('d = 2: difference to the stored solution', 'stored solution #', 1e-5), number('Delta', r'Delta +#', x['Delta'][0], x['Delta_error'][0]), number('nu', r'/d +#', x['nu'][0], x['nu_error'][0])]),
    ('12', 'exponents/direct.py 3', [below('d = 3: difference to the stored solution', 'stored solution #', 1e-5), number('Delta', r'Delta +#', x['Delta'][4], x['Delta_error'][4]), number('nu', r'/d +#', x['nu'][4], x['nu_error'][4])]),
    ('12', 'exponents/errors.py', [number('d = %g: error of %s' % (d, name), r'(?:\A|\n)d = %s .*?   Delta = [^\n]*?' % re.escape('%g' % d) + ('' if name == 'Delta' else '%s = ' % name) + r'\d\.\d+\(#\)', x[name + '_error'][k] * 1e4, 2.01) for k, d in enumerate(x['d']) for name in ('Delta', 'beta', 'nu')]
     + [number('d = 3, two loops: error of %s' % name, r'd = 3, two loops .*?   Delta = [^\n]*?' + ('' if name == 'Delta' else '%s = ' % name) + r'\d\.\d+\(#\)', x['two_loops_error'][k] * 1e4, 1.01) for k, name in enumerate(('Delta', 'beta', 'nu'))]),
    ('1', 'exponents/plane.py', [number('%s meet at the solution: %s' % (name, symbol), label + r' +Delta = ' + before + '#', x[symbol][4], 7e-4) for symbol, before in (('Delta', ''), ('beta', r'\S+, beta = '))
                                 for name, label in (('modulus and phase of the pressure', 'pressure: modulus and phase'), ('modulus and phase of the strength', 'strength: modulus and phase'), *[2 * ('%s of pressure and strength' % k,) for k in ('moduli', 'phases')])]),
    ('2', 'exponents/exact_exponents.py', [number('error of F_0 - F for the exact exponents, order %d, per cent' % J, r'order %d: .*?= \S+ \(#' % J, x, 0.2) for J, x in zip((12, 14), P['exact_exponents']['pressure'])]
     + [number('error of the strength, order %d, per cent' % J, r'order %d: .*?\|G\| = \S+ \(#' % J, x, 0.35) for J, x in zip((12, 14), P['exact_exponents']['strength'])]),
    ('2', 'exponents/scan.py', [says('d = 2, 2.5, 3: one minimum of the misfit below 100', 'minima below 100: 1', 3)]),
    ('12', 'exponents/inputs.py', [below('weight of a droplet to one loop, series and determinants', 'largest difference #', 0.005)]),
    ('12', 'dimensions/hard_spheres.py', [below('constants of hard spheres in d dimensions, new and stored', 'the inputs of the exponents #', 2e-5)]),
    # ------------------------------------------------------------------------------------- the gas of droplets at the Yang-Lee edge
    ('12', 'yang_lee_edge/cluster_series.py', [number(label, r'hard %s:.*?mean .*?%s = #' % (name, k), NUMBERS['hard_spheres'][key]) for label, name, key, k in series]
     + [number('four dimensions: %s' % k, r'four dimensions:.*?mean .*?%s = #' % k, NUMBERS['hard_spheres'][key]) for k, key in (('Y_c', 'Yc_d4'), ('p_c', 'pc_d4'), ('A_p', 'Ap_d4'))]
     + [below('function of the package against the calculation, disks', r'circle \|Y\| < \|Y_c\|: # \(disks\)', 1e-4), below('spheres', r'\(disks\), # \(spheres\)\ntest', 1e-4)]),
    ('2', 'yang_lee_edge/hard_spheres.py', [number('ten coefficients, %s, d = %d' % (k, d), r'd = %d: b_k.*?k >= 4: +(?:\S+ = +\S+ +){%d}\S+ = +#' % (d, i), P['ten_coefficients']['d%d' % d][i], s)
                                            for d in (2, 3) for i, (k, s) in enumerate((('Yc', 0.00015), ('pc', 0.0005), ('Ap', 0.05)))] + [number('rods on a line, p_c', r'd = 1:.*?p_c = #', -1, 0.003)]),
    ('12', 'yang_lee_edge/pressure_curve.py', PRESSURE + [below('d = 2, new and stored', 'stored curves: d = 2 #', 1e-4)]),
    ('12', 'yang_lee_edge/one_function.py', [below('deviation from the law of the gas, dilute, per cent', r'0\.00 < \|Y/Y_c\| < 0\.05: #', P['one_function']['deviation'][0]), below('up to the critical point', r'0\.05 < \|Y/Y_c\| < 0\.90: #', P['one_function']['deviation'][1])]
     + [number('%s at the edge, %s' % (name, part), r'at the edge.*?%s = %s#' % (label, before), P['one_function'][name][k], tolerance) for name, label in (('activity', 'Y/Y_c'), ('pressure', 'p/p_c')) for k, (part, before, tolerance) in enumerate((('modulus', '', 0.002), ('phase', r'\S+ exp\(', 0.004)))]),
    ('12', 'yang_lee_edge/two_dimensions.py', [number('Delta', 'Delta = #', P['gap_exponent_d2']['Delta']), number('sharp contact', r'of the walls: #', 1.9032, 1e-4), below('six points, difference in per cent', 'largest difference # per cent', 0.3)]),
    ('2', 'yang_lee_edge/edge_pressure.py', [number('d = 2, known function, p/p_c', 'smooth deformations +p/p_c = #', e['pressure_theory_d2'][0], 0.01), number('phase', r'smooth deformations +p/p_c = \S+ exp\(#', e['pressure_theory_d2'][2], 0.01),
                                              number('d = 2, (F_0 - F)/z', r'ratio #', *e['ratio_d2'][:2]), number('phase', r'ratio \S+ exp\(#', *e['ratio_d2'][2:]), number('second order', 'by the factor #', 1.03, 0.005),
                                              number('metastable direction, one droplet', 'weight of one droplet #', 0.980, 0.006), number('strength of the singularity', r'strength of the singularity \|G\| = #', 0.936, 0.002), number('strength/pressure', r'known function.*?strength/pressure, free of the contact distance: #', 1.00, 0.03),
                                              number('d = 3, gas, order 20, p/p_c', r'  20 +\S+ exp\(\S+ i\) +\S+ +#', e['pressure_d3'][0], 0.03), number('phase', r'  20 +\S+ exp\(\S+ i\) +\S+ +\S+ exp\(#', *e['pressure_d3'][2:]),
                                              number('d = 3, strength/pressure', r'\A.*?strength/pressure, free of the contact distance: #', 1.01, 0.06), number('(2R)^3 |F - F_0|', r'\(F - F_0\) = #\(', 0.103, 0.003), number('phase', r'\(F - F_0\) = \S+ exp\(#', 0.872, 0.006), number('strength', r'exp\(\S+ i\),  \|G\| = #\(', 1.30, 0.03)]),
    ('2', 'yang_lee_edge/three_dimensions.py', [number('activity of the counted droplets/Y_c', r'one law, w >= 12 +#', *e['activity_d3'][:2]), number('phase', r'one law, w >= 12 +\S+ +#', *e['activity_d3'][2:]),
                                               number('C', r'one law, w >= 12 +\S+ +\S+ +#', P['one_law']['C']), number('c_1', r'one law, w >= 12 +\S+ +\S+ +\S+ +#', P['one_law']['c1']),
                                               *(number('C(%s)' % w, r'counted droplets: .*?# at w = %s(?:,|\n)' % re.escape(w), x, 0.2) for w, x in P['one_law']['amplitude'].items()),
                                               number('(F_0 - F)/z against hard spheres', 'z from the counted droplets +#', *e['ratio_d3'][:2]), number('phase', r'z from the counted droplets +\S+ exp\(#', *e['ratio_d3'][2:]),
                                               number('the same, z calculated to three loops', 'z calculated to three loops +#', *e['ratio_calculated_d3']),
                                               *(number('gap exponent from Y = Y_c alone, %s' % name, r'constants of field theory +' + r'\S+, ' * k + '#', v, 6e-4) for k, (name, v) in enumerate(zip(('one loop', 'two loops', 'three loops', 'counted'), P['gap_exponent_d3']['Delta']))),
                                               number('phase for the variation of two loops', r'of two loops +\S+ exp\(#', 0.10, 0.015), number('three loops', r'of three loops +\S+ exp\(#', 0.03, 0.015), number('phase without variation', r'C\(w\) constant +\S+ exp\(#', 0.18, 0.015),
                                               number('next critical point, angle', 'point: #', 22, 1), number('field', r'h_edge\| = #', 0.85, 0.015)]),
    ('2', 'yang_lee_edge/bounds.py --coarse', [number('d = 2: upper bound on Delta', 'Delta <= #', 1.915, 0.005), number('lower bound', 'Delta >= #', 1.838, 0.001), number('d = 3: upper bound', r'd = 3.*?Delta <= #', 1.605, 0.01)]),
    ('2', 'yang_lee_edge/field_theory_2d/circle.py', [number('activity/Y_c', r'mean activity/Y_c +#', *e['activity_d2'][:2]), number('phase', r'mean activity/Y_c +\S+ exp\(#', *e['activity_d2'][2:]),
                                                     number('contact distance, measured', r'mean d_c/2R +#', 1.316, 0.002), number('phase', r'mean d_c/2R +\S+ exp\(#', -0.201, 0.002),
                                                     number('pressure with this contact distance', 'pressure of disks: #', *e['pressure_d2'][:2]), number('phase', r'pressure of disks: \S+ exp\(#', *e['pressure_d2'][2:])]),
    ('2', 'yang_lee_edge/field_theory_2d/critical_points.py', [same('Yang-Lee edge, new and stored |xi|', r'\|xi\| = #.*?stored \(level 20\): #', 1e-6)]),
    ('12', 'yang_lee_edge/polygons.py', [below('connection formula', 'two sides #', 1e-20), number('first critical point', r'points w = #', 4.77, 0.005), number('Delta', r'arg w/pi = #', 1.5, 1e-9)]),
    ('2', 'yang_lee_edge/loop_gases.py', [number('n = 0.7: Delta', r'0\.70 +#', 1.89, 0.005), number('n = 1.3: Delta', r'1\.30 +#', 1.86, 0.0055), number('agreement at n', 'agreement at n = #', 1.001, 5e-4)]),
    ('2', 'yang_lee_edge/cubic_oscillator.py', [number('barrier at the edge', r'\n 1 +\S+ \S+ i +#', P['second_order']['one_dimension'][0], 0.01), number('p/p_c', r'\n 1 .*? i\) +#', P['second_order']['one_dimension'][1], 0.001),
                                                number('phase', r'\n 1 .*? i\) +\S+ exp\(#', P['second_order']['one_dimension'][2], 0.005),
                                                number('(F_0 - F)/z against hard rods', r'z:  \S+ exp\(\S+ i\) and #', *e['ratio_d1'][:2]), number('phase', r'z:  \S+ exp\(\S+ i\) and \S+ exp\(#', *e['ratio_d1'][2:]), number('strength against hard rods', r'A/\(E_0 - E\):  #', *e['strength_d1'])]),
    # ----------------------------------------------------------------------------------------------------------- equation of state
    ('12', 'equation_of_state/comparison.py', [number('deviation from the simulation, per cent', 'this work  +#', 100 * P['scaling_function']['largest_deviation'], 2e-4)]
     + [number(name, name + ' +#', P['scaling_function']['earlier_forms_percent'][key], 0.05) for name, key in (('polynomial, 2002', 'polynomial_2002'), ('field theory, 2003', 'guida_zinn_justin_form_2003'),
                                                                                                             ('simulation fit, 2023', 'simulation_fit_2023'), ('linear model', 'linear_model'))]),
    ('12', 'equation_of_state/formula_fit.py', [below('error of the closed formula, M', r'the formula: M #', 1.35e-5), below('susceptibility', r'the formula: M \S+ chi #', 1.15e-4)]),
    ('12', 'equation_of_state/dispersion.py', [below('magnetization from the decay, relative difference', 'largest relative difference #', 1e-10), below('spontaneous magnetization from the decay', 'relative difference to B #', 1e-10)]),
    ('12', 'equation_of_state/hard_sphere_test.py', [number('pressure from the closed formula, real part', r'droplets   p   = #', e['formula'][0], 0.0006), number('imaginary part', r'droplets   p   = \S+ # i', e['formula'][1], 0.0006)]),
    ('12', 'equation_of_state/ratios_3d.py', [number(k, (r'z_edge\n' if i == 0 else r'z_hat\n') + r'computed, a = \S+' + column(j), r3[k]) for i, names in enumerate(ratios) for j, k in enumerate(names)]
     + [number('%s, earlier simulation' % k, r'z_edge\ncomputed, a = \S+' + column(j), P['ratios_literature'][k]) for j, k in ((0, 'U2'), (5, 'A_ratio'))]),
    ('2', 'equation_of_state/cumulants.py', [number(k, k + ' +#', x, 0.001) for k, x in P['cumulants'].items()] + [below('form with three coefficients, deviation in per cent', r'three coefficients(?: +\S+){4} +#', 0.02)]),
    ('2', 'equation_of_state/metastable.py', [number('Im M/M_0 at y = 0.10', r'order 20:(?: +\S+){3} +#', 0.0368, 1e-4), number('C+ x_e/B', 'x_e/B = #', 0.4121, 3e-4), number('|y_e|', r'\|y_e\| = \S+ x_e/B = #', 0.0874, 1e-4)]),
    ('2', 'equation_of_state/function_2d.py', [number('sum rule for the magnetization', 'sum rule: B = #', 1.3578383, 1e-6), below('formula for d = 2, error of M', 'error of M #\n', 6e-5)]),
    ('2', 'equation_of_state/solved_cases.py', [says('five solved equations of state', ' ok', 5)]),
    ('2', 'equation_of_state/twelve_coefficients.py', [number('closest singular point, |z|', r'n = 6 \.\.\. 11: \|z\| = #', 2.42, 0.005), number('angle', r'n = 6 \.\.\. 11: \|z\| = \S+, #', 48.2, 0.06)]),
    ('2', 'equation_of_state/zeros.py', [number('edge', r'\^\(1/2\) = #', 1.1475, 1e-4), number('first zero, mean deviation in per cent', 'zero 1: weighted mean #', 0, 0.5)]),
    # ------------------------------------------------------------------------------------------------------------- single droplets
    ('12', 'droplets/count/fit.py', [number('C', r'\nC = #', NUMBERS['droplet_density']['C'], 0.05), number('two dimensions, counted/exact', r'constant = #', 1.0, 0.005)]),
    ('2', 'droplets/count/density.py --box box_0.236025_48', [below('difference to the stored points', 'stored points: #', 1e-5)]),
    ('2', 'droplets/count/small.py', [number('A(%g)' % w, r'\nA\(w\)' + column(k), x, s) for k, (w, x, s) in enumerate(zip(*(P['small_droplets'][k] for k in ('w', 'A', 'error'))))]),
    ('2', 'droplets/count/barrier.py', [number('a', r'\na = #', P['barrier']['a_direct'], 1e-4)]),
    ('12', 'droplets/decay/imaginary_part.py', [number('A(%g)' % w, r'\n +mean without order 18' + column(k + 1), x, s) for k, (w, x, s) in enumerate(zip(P['decay']['w'], P['decay']['A'], P['decay']['error']))]
     + [number('measured/calculated', r'11 \.\.\. 18: +kappa = #', P['decay']['ratio'], 0.01)]),
    ('12', 'droplets/decay/rate.py', [number('rate, weak field', 'Gamma/A = #', P['decay_rate']['prefactor']), number('A(w)/C at w = 10', r'\n +10 +\S+ +\S+ +#', 0.34, 0.0101), number('at w = 16', r'\n +16 +\S+ +\S+ +#', 0.70, 0.0101), number('exclusion at w = 10', 'exclusion at w = 10: #', 0.67, 0.0101),
                                         below('function of the package, per cent', 'in per cent: #', 2), number('1 + 1 dimensions, exponent', r'0\.99: \S+ \S+ \S+ #', 1, 1e-4)]),
    ('2', 'droplets/quantum_lattice/amplitudes.py', [number('lifetime of 32 x 32 spins', r'2\.60   0\.0888   10 .*?\)\s+#', P['decay_rate']['lifetime'], 0.5)]),
    ('2', 'droplets/one_loop/constant.py', [number('C(0.1024)', r'C\(0\.1024\) = #', 19.23, 0.01)]),
    ('2', 'droplets/two_loop/logarithm.py', [says('coefficient of ln(w)/w: -1/3', 'S^n -1/3')]),
    ('12', 'droplets/two_loop/weight.py', [number('two loops in one dimension, cubic barrier', 'cubic barrier: X = #', -169 / 64, 1e-6), number('double well', 'double well:   X = #', -71 / 48, 1e-6), number('constant in two dimensions', r'd = 2, 10 droplets.*?b = #', 0, 3e-4),
                                          number('constant in three dimensions', r'd = 3, 19 droplets.*?b = #', 0.8033, 3e-4), number('two-loop term of ln C, times s', 'two-loop term of ln C: #', -0.01409, 5e-5), number('C(0.1028)', 'to one loop, # to two', 16.96, 0.06)]),
    ('2', 'droplets/two_loop/finite_size.py', [below('one droplet again, difference to the stored values', 'to the stored values #', 1e-4), number('ln C(13)', r'\nw = 13' + column(3), 2.584, 0.002), number('ln C(20)', r'\nw = 20' + column(3), 2.660, 0.002)]),
    ('2', 'droplets/three_loop/one_dimension.py', [number('third order, cubic potential, exact', r'X_3 = # \(-18267', -18267 / 2048, 1e-9), number('from the graphs', r'\ncubic potential, graphs.*?X_3 = #', -18267 / 2048, 1e-9), number('double well', r'\ndouble well, graphs.*?X_3 = #', -315 / 128, 1e-9),
                                                   below('program for droplets', 'to the graphs above #', 1e-6)]),
    ('2', 'droplets/three_loop/homogeneous_phase.py', [number('magnetization, coefficient of a^3', r'M_0    = 1 \+ \S+ a \S+ a\^2 # a', t['magnetization'], 6e-5), number('correlation length', r'1/xi\^2 = 1 \+ \S+ a \S+ a\^2 # a', t['length'], 6e-5), same('relation at order a^3', 'ln chi = #,.*?= #', 2e-7)]),
    ('2', 'droplets/three_loop/wall_on_circle.py', [number('wall on a circle, constant', 'from l >= 10: #,', t['circle'][0], 1e-5), number('coefficient of 1/l', r'free as well: \S+ #,', t['circle'][1], 0.003)]),
    ('2', 'droplets/three_loop/wall_on_circle.py 8', [below('one length again', 'stored X_3 #', 1e-7)]),
    ('2', 'droplets/three_loop/wall_on_sphere.py', [number('interface tension, third order, smallest', 'T_3 = #', t['tension']), number('largest', r'T_3 = \S+ \.\.\. #', t['tension'])]
     + [number('tension and coupling, order %d' % (k + 1), r'2/u_R\)\(1' + r' \S+ u(?:\^\d)?' * k + ' #', x, 6e-5) for k, x in enumerate(t['tension_and_coupling'])] + [number('tension at the zero of the beta function', r'beta function, .*?: Sigma xi\^2 = #', 0.108, 6e-4)]),
    ('12', 'droplets/three_loop/weight.py', [below('T_3 from the droplets and stored function', 'stored function #', 1e-5), number('interface tension from the droplets alone', r'droplets alone: (?:.*?, ){4}#\(', t['tension_from_droplets'])]
     + [number('w = %g: C(w) to %s loops' % (w, name), r's = 0\.1028.*?\nw = %s ' % re.escape('%g' % w) + column(k), t[name][i], 0.051) for i, w in enumerate(t['w']) for name, k in (('two', 9), ('three', 10))]
     + [number('w = 13: %s' % name, r's = 0\.1028.*?\nw = 13 ' + column(k), x, 0.0051) for k, (name, x) in enumerate(zip(('droplet', 'one loop', 'two loops', 'three loops'), t['terms_13']))]
     + [number('C for large barriers, three loops', 'to two loops, #', t['C']), below('C(w) = 16 exp(-6/w), largest deviation in per cent, real barriers', 'deviation at most #', t['short_formula'][0] + 0.5), below('at the edge', 'between 10 and 60, #', t['short_formula'][1] + 0.5)]
     + [number('complex droplet, %s: %s part of T_3' % (name, part), r'\n   mean ' + before + pattern, x, s) for name, before, values in (('calculated', '', t['complex_droplet']), ('function', '.*?function ', (t['complex_function'][0], 6e-4, t['complex_function'][1], 6e-4)))
        for part, pattern, x, s in (('real', '#', *values[:2]), ('imaginary', r'\S+ # i', *values[2:]))]
     + [number('phase %s, difference of the %s parts' % (phase, part), r'exp\(%s i\) .*? i +.*? i +%s' % (re.escape(phase), pattern), 0, limit + 0.005) for phase in ('0.37', '0.45') for part, pattern, limit in zip(('real', 'imaginary'), ('#', r'\S+ # i'), t['complex_others'])]
     + [number('phase %g, higher momenta: %s part of T_3' % (q[0], part), r'exp\(%.2f i\), higher momenta:.*?mean ' % q[0] + pattern, x, s) for q in t['complex_higher'] for part, pattern, x, s in (('real', '#', *q[1:3]), ('imaginary', r'\S+ # i', *q[3:]))]),
    ('2', 'droplets/three_loop/translations.py', [below('other conditions on the translations, change of X_3', 'of the sum #', 3e-5), number('of a single graph', 'change of a graph #', 0.74, 0.005)]),
    # -------------------------------------------------------------------------------------------------------- contact of two droplets
    ('2', 'droplets/walls/attraction.py', [number('K_0', r'K_0 = #;', P['walls']['K0'], 0.005), number('power of L', r'2 omega #', 0, 0.03)]),
    ('2', 'droplets/walls_2d/contact_distance.py', [number('mean over the zeros of the Airy function', '<M> = #', 1.2551, 6e-5)] + [number(k, k + ' = #', NUMBERS['ising2d'][k], 2e-7) for k in ('mu1', 'mu3', 'v3')]),
    ('2', 'droplets/contact/measured_attraction.py', [number('contact volume from the measured attraction/calculated, smallest', 'modulus #', 0.9, 0.05), number('largest', r'modulus \S+ to #', 1.0, 0.055), number('phase', 'phase #', -0.3, 0.05), number('phase', r'phase \S+ to #', -0.1, 0.05),
                                                       number('range at w = 50, measured/calculated', r'\n +50 .*? #\n', 1.07, 0.02), number('at w = 25', r'\n +25 +\S+ \S+ +\S+ +\S+ +#', 1.17, 0.03)]),
    ('2', 'droplets/contact/solved_droplet.py', [number('volume without fluctuations', r'solved droplet: +#', 1.98, 0.01)]),
    ('12', 'droplets/contact/excluded_volume.py', [number('volume, measured constants', r'\^3 = #', v[0], 0.0101), number('phase', r'\^3 = \S+ exp\(#', v[2], 0.0101), number('constants of field theory', 'measured constants, #', P['contact']['volume_theory_d3'][0], 0.0101),
                                                   number('phase', r'measured constants, \S+ exp\(#', P['contact']['volume_theory_d3'][1], 0.0101), number('second order', 'by the factor #', 1, 0.0015)]),
    # ------------------------------------------------------------------------------------------------ dimensions, complex temperature
    ('2', 'dimensions/gap_exponent.py', [below('sharp contact, largest deviation of arg w/pi', r'which is # in arg', 0.03), below('Delta(d) with the attraction, largest deviation', r'd >= 2\.1: # with', 0.009)]),
    ('2', 'dimensions/gap_exponent.py --run 3 3.5', [number('d = 3', r'3\.000.*?Delta = #', 1.55841, 2e-5), number('d = 3.5', r'3\.500.*?Delta = #', 1.51754, 2e-5)]),
    ('2', 'dimensions/below_two.py', [number('C(2)', r'C = #', 0.202642, 1e-6), number('second critical point overtakes the first one at d', r'direction at d = #', 1.8, 0.005), number('known exponents reach the bound at d', r'the bound at d = #', 1.7, 0.02)]),
    ('2', 'complex_temperature/finite_size_law.py', [number('modulus at arg t = 150', r'\n +150 +#', 0.988, 0.001), number('phase', r'\n +150 +\S+ \(.*?\) +#', -1.6, 0.1)]),
    ('2', 'complex_temperature/exceptional_points.py chain 10 9', [below('difference to the stored positions', 'stored positions: #', 1e-7)]),
    # -------------------------------------------------------------------------------------------------------------- bubbles and mesons
    ('3', 'bubbles_and_mesons/spin_chain/distances.py --chain 0.75 0.06', [number('first distance, matrix elements to first order in the field', 'two bubbles #', m['bubbles'][0], 0.15)]),
    ('3', 'bubbles_and_mesons/spin_chain/distances.py', [number('distance of two bubbles, n = %d' % (n + 1), r'bubbles r_n' + column(n), x, 0.015) for n, x in enumerate(m['bubbles'])]
     + [number('energy of the meson/eps, n = %d' % (n + 1), r'meson E_n/eps' + column(n), x, 0.015) for n, x in enumerate(m['mesons'])]
     + [below('25 distances against the mesons, largest difference in sites', '25 distances: #', 0.02), number('width of a bubble', r'= # sites wide', m['width'], 0.05)]),
    ('3', 'bubbles_and_mesons/spin_chain/true_vacuum.py', [number('frequency %d of the magnetization' % (n + 1), r'of the magnetization:' + column(n), x, 1.5e-4) for n, x in enumerate(NUMBERS['spin_chain']['meson_energies']['0.75, 0.06'][:5])]
     + [number('energy difference of the vacua, terms to h^3', r'term h\^3 #', *NUMBERS['spin_chain']['energy_difference']['0.75, 0.06'])]),
    ('3', 'bubbles_and_mesons/spin_chain/false_vacuum.py', [number('from the time evolution, g = 0.6, h = 0.15: distance %d' % (n + 1), r'bubbles r_n' + column(n), x, 0.06) for n, x in enumerate((10.35, 13.51, 15.87))]),
    ('3', 'bubbles_and_mesons/spin_chain/magnetization.py', [number('deviation from independent bubbles at time 20', r'\n 20' + column(3), m['deviation'], 5e-4), number('of which interaction', r'\n 20 .*?\+ #', m['interaction'], 0.001),
                                                            number('gas of bubbles - exact, time 5', r'difference\n  5' + column(2), 0, 1e-3)]),
    ('3', 'bubbles_and_mesons/spin_chain/one_pulse.py', [number(name + ', n = %d' % (n + 1), r'\n %d +\d+ +%s' % (n + 1, pattern), x, 0.006) for n in (0, 1)
                                                        for name, pattern, x in (('distance r_n', '#', m['pulse'][n]), ('E_n/eps', r'\S+ +#', m['pulse_mesons'][n]), ('random positions', r'\S+ +\S+ +#', m['pulse_random'][n]))]),
    ('3', 'bubbles_and_mesons/spin_chain/exact_ring.py', [below('one pulse, ring of 16 spins and infinite chain', 'largest difference #', 1e-6), number('lightest meson, ring', r'ring of 16 spins +#', 3.6417, 1e-4), number('and two walls', r'first order +#', 3.6417, 0.02)]),
    ('3', 'bubbles_and_mesons/field_theory/mesons.py', [number('excluded area, first coefficient', r'\[1 \+ #', m['area'][0], 6e-5), number('second coefficient', r'\^\(2/3\) \+ #', m['area'][1], 6e-5)]),
    ('3', 'bubbles_and_mesons/field_theory/scaling_function.py', [number('free energy at the edge above T_c, imaginary part', 'Im F = #', -0.25, 1e-7), below('magnetization against another representation', 'relative difference #', 2e-5)]),
    ('3', 'bubbles_and_mesons/field_theory/decay_rate.py --run 0.7', [below('energy difference on a circle, new and stored', 'difference of eps #', 1e-8), below('rate, new and stored', 'difference of the rate #', 1e-6)]
     + [number('rate/single bubbles at lambda = %s' % x, r'\n %s0' % x.replace('.', r'\.') + column(3), y, 3e-5) for x, y in m['rate'].items()]
     + [number('the same on a circle, lambda = 0.7', r'\n 0\.70' + column(4), m['rate']['0.7'], 2e-4), below('largest deviation for 0.6 < eps < 1 in per cent', 'for 0.6 < eps < 1: #', m['largest_rate_deviation'])]),
    ('3', 'bubbles_and_mesons/field_theory/gas_of_bubbles.py', [number('excluded area, third coefficient', r'\^\(4/3\) #', -0.1291, 1e-4), number('exact pressure/single bubble at 65 degrees', r'\n +65\.0' + column(0), 1.460, 0.001),
                                                               number('hard disks with the exclusion by mesons', r'\n +65\.0' + column(4), 1.435, 0.001), below('largest deviation below 67 degrees in per cent', 'exclusion by mesons # per cent', 3)]),
    ('123', 'bubbles_and_mesons/field_theory/gap_exponent.py', [number('Delta, distances of the bubbles from the mesons', r'from mesons +\S+ +#', m['gap_exponent'], 6e-4), number('Delta, size of a bubble', r'size of a bubble +\S+ +#', m['gap_exponent_bubble'], 6e-4)]),
    ('3', 'bubbles_and_mesons/phi4/walls.py', [number('phi^4 theory, g = 0.10: bound pair m/M', r'\n 0\.10' + column(3), m['bound_mass'], 0.006)]),
    ('3', 'bubbles_and_mesons/phi4/bound_pair.py', [number('first crossing/diameter', r'\n +0\.40' + column(2), m['bound_crossing'], 0.005), number('eps L/M_0', r'\n +0\.40' + column(3), m['bound_ratio'], 2e-4)]),
    ('3', 'bubbles_and_mesons/phi4/two_bubbles.py', [number('levels at complex eps, rms distance, mesons of the phi^4 theory', r'second level #', 0.68, 0.05), number('mesons of the Ising theory', r'phi\^4 theory and #', 3.1, 0.2)]),
    # ------------------------------------------------------------------------------------------- hard cubes, hard bodies, Bethe lattice
    ('4', 'hard_cubes/hard_squares.py', [says('transfer matrix against enumeration', 'five boxes: equal'), number('R_1', r'R_1 = #', q['R1'], 2e-6), number('R_2', r'R_2 = #', q['R2'], 1e-6),
                                         number('zero closest to -R_2, 16 x 16 sites', r'l = 2:.*?L = 16 #', q['nearest_zero_16'], 6e-4)]),
    ('4', 'hard_cubes/restricted_ensemble.py', [says('transfer matrix against all configurations, four boxes', 'configurations: equal', 4), says('box of 6 x 6 sites', 'stored polynomial: equal')]),
    ('4', 'hard_cubes/zeros.py', [below('zeros computed again', 'stored ones: #', 1e-12), below('stored zeros of the larger boxes', 'relative error: #', 1e-12)]
     + [number('smallest |z_2|/R_2, %s' % name, r'\n10 x 10 sites ' + column(k), q['nearest_zero'][key], 6e-4) for k, (name, key) in enumerate((('K = 1', '1'), ('K = 1.5', '1.5'), ('K = 2', '2'), ('K = 3', '3'), ('hard squares', 'squares')))]
     + [says('two zeros inside at K = 1, none at K = 2', 'K = 1: 2,  K = 1.5: 0,  K = 2: 0')]),
    ('4', 'hard_cubes/theorem_in_numbers.py', [below('error of the gas law/[exp(-4K)|V|]', 'largest: #', q['deviation'])] + [number('K for delta = %s' % d, r'delta = %s .*?K >= #' % d, x, 0.05) for d, x in zip((0.5, 0.25, 0.125), q['smallest_K'])]),
    ('6', 'hard_bodies/zeros_of_rods.py', [number('sum of the moduli', r'int \|f\| = #', b['moduli'], 0.5)] + [number('zero %d of equal rods' % (n + 1), r'lengths\n' + r'[^\n]*\n' * n + r' +#', x, 1e-6) for n, x in enumerate(b['nearest_zeros'])]
     + [below('displacement of these zeros', 'critical activity: #', b['displacement']), below('zeros, new and stored', 'stored zeros #', 1e-12)]),
    ('6', 'hard_bodies/pressure_of_rods.py', [says('shift of the branch point', '(alpha**2 - alpha + 1)/4'), number('alpha = 0.5, |w| = 240', r'alpha = \+0\.5, \|w\| = 240:  #', 0.1875, 2e-4), below('difference of the pressures/(kappa eps)', r'\de-\d\d +#\n', 0.003)]),
    ('6', 'hard_bodies/energies.py', [says('boxes, one unstable direction', '-1 (1 times), 1 (1 times)'), says('boxes, d = 3', '-2 (1 times), 1 (2 times)'), says('ellipsoids, d = 2, 3, 4', 'order 0: 1, order 1: 0, order 2 minus the formula: 0', 3)]),
    ('6', 'hard_bodies/conditions.py', [number('window of Theorem %d, d = %d' % (k + 1, d), r'd = %d: .*?' % d + ('opens' if k == 0 else 'Theorem 2') + r' at ln\|w\| = #', b['windows'][d - 2][k], 0.5) for d in (2, 3) for k in (0, 1)]
     + [below('Lemma 6, change divided by the bound', 'largest change #', 1), number('smallest factor of Lemma 9', 'samples: #', 0.12, 0.005), says('one minus the overlap of boxes is not a test function', 'product of intervals: False')]),
    ('6', 'hard_bodies/rods.py', [number('|w| = 800, eps = 0.3: int |f|/|Y|', r'800   0\.30 +#', 11.74, 0.01), below('difference of the free energies', r'800   0\.30 +\S+ +#', 0.0009), says('number of zeros grows with the length', 'L = 6: 3,  L = 12: 6,  L = 24: 12')]),
    ('6', 'hard_bodies/three_balls.py', [below('integral over the sizes of three balls/|Y|^3', r'\n +\d+   0\.\d+ +\S+ +\S+ +#', 1.6), number('bound by absolute values at |w| = 10000', r'10000 +\S+ +\S+ +\S+ +\S+ +#', 922, 1)]),
    ('6', 'hard_bodies/rectangles.py', [below('largest integral over a box/|Y|', r'\n +\d+   0\.\d+ +\S+ +#', 1.4), number('|w| = 800, two rectangles against squares', r'800    2 +#', 0.994, 0.003)]),
    ('6', 'hard_bodies/ellipses.py', [below('contact function - linear function, largest value/eps^2', r'eps = 0\.\d+:  #;', 0.8), says('no disagreement with the other criterion', ';  0 of ', 3),
                                      number('|w| = 800, |y| = 1: linear condition', r'800   0\.150 +\S+ +\+0\.0000 +#', 0.509, 0.001)]),
    ('5', 'bethe_lattice/coefficients.py', [says('coefficients from the recursion relation', 'all coefficients equal'), says('no zero in (0, u_c], n <= 30, for seven values of q', 'orders with a zero in (0, u_c]: none', 7), says('all zeros in (u_c, 1)', 'in (u_c, 1): True', 7)]),
    ('5', 'bethe_lattice/coefficients.py --print 4 3', [says('third coefficient, equal to that of the square lattice', 'L_3 = u^4 (6 - 16 u + 31/3 u^2)')]),
    ('5', 'bethe_lattice/proof_steps.py', [says('all steps of the proof', 'all steps confirmed'), says('Hankel determinants', ': 4, 3, 8, 5;')]),
    ('5', 'bethe_lattice/square_lattice.py', [says('no zero for n <= 28', 'with a zero in 0 < u <= 0.1716: none')]),
    ('7', 'false_vacuum/cubic_oscillator.py', [number('Yang-Lee edge', 'lambda_0 = #', f['edge'], 1.5e-7), number('|b| at the edge', r'\|b\| = #\n', f['edge_coupling'], 5e-5), number('two excited levels meet, Re lambda', 'conjugates:\n +lambda = #', f['meeting'][0], 1e-6),
                                                number('Im lambda', r'conjugates:\n +lambda = \S+ #', f['meeting'][1], 1e-6), below('zeros of the partition function, new and stored', 'stored zeros #', 1e-6),
                                                number('two dimensions, line of equal weight', 'equal weight #', f['equal_weight'], 5e-4), number('largest l', r'l\(\|b\|\) #', f['largest_l'], 5e-5)]),
    ('7', 'false_vacuum/bounce.py', [number('two loops in one dimension', 'two loops: #', -169 / 64, 1e-6), number('action', 'c = #', f['bounce'][0], 1e-5), number('prefactor', r'2 pi\) = #', f['bounce'][1], 1e-5), number('two loops', 'two loops a = #', f['bounce'][2], 1e-4)]),
    ('7', 'false_vacuum/decay_rate.py', [below('false vacuum at |b| = 0.1 and 0.2, difference to the table', 'largest difference to the table #', 1e-5), number('smallest gap', 'at least # m', f['gap'], 0.005), number('largest rate/G', 'Gamma = # G', f['largest_rate'], 5e-5), number('maximum without the relation', 'without the relation: b = #', 0.698, 0.002),
                                         below('two couplings of one theory', r'- 1: .*?[-+]?# at b = 3,', 5.1e-4)]),
    ('7', 'false_vacuum/edge_2d.py', [number('Yang-Lee edge', 'extrapolated: l_0 = #', *f['edge_2d']), number('coupling', r'l_0 = \S+  b = #', *f['edge_coupling_2d'])]),
]

FULL = [
    ('2', 'yang_lee_edge/edge_pressure.py --table', [number('d = 3, one droplet, order 22, C+/C-', r'\n  22 +\S+ exp\(\S+ i\) +\(#\)', P['ratios']['U2'])]),
    ('2', 'yang_lee_edge/field_theory_2d/levels.py', [below('levels on the circle, new and stored', 'stored values #', 1e-5), below('levels against disks', r'units of 2 pi/L: \S+ \(first level\), #', 0.04)]),
    ('2', 'yang_lee_edge/field_theory_2d/circle.py --table', [below('contact distance at ten fields, new and stored', 'stored values #', 1e-3)]),
    ('2', 'yang_lee_edge/field_theory_2d/critical_points.py 20 2:-70:12.6,14', [same('second point, new and stored |xi|', r'\|xi\| = #.*?stored \(level 20\): #', 1e-6)]),
    ('2', 'equation_of_state/cumulants.py --fit', []),
    ('12', 'yang_lee_edge/pressure_curve.py --all', PRESSURE + [below('d = 3, new and stored', r'stored curves: d = 2 \S+, d = 3 #', 1e-4)]),
    ('12', 'exponents/direct.py 3 --orders 14:26', [below('d = 3, all orders, difference to the stored solutions', 'to the stored solutions #', 2e-5)]),
    ('12', 'exponents/errors.py 3', [below('changes, new and stored', 'to the stored changes #', 2e-5)]),
    ('1', 'exponents/plane.py --check', [below('five points of the plane again', 'to the stored grid #', 1e-5)]),
    ('12', 'exponents/direct.py 3 --sigma 0.0757', [number('exponent of the edge from loop expansions: change of %s' % name, 'changes ' + before + '#', v, 1.01e-4) for name, before, v in zip(('Delta', 'beta'), ('', r'\S+, '), x['loops_only'])]),
    ('12', 'exponents/direct.py 3 --measured', [below('contact with constants measured in magnets, new and stored', 'to the stored solutions #', 1e-5)]),
    ('12', 'exponents/direct.py 3 --sharp', [number('sharp walls: Delta', 'Delta = #', x['sharp_walls'], 0.0005), number('change of Delta', 'changes #', 0, 0.001)]),
    ('2', 'yang_lee_edge/bounds.py', [number('d = 2: upper bound on Delta', 'Delta <= #', 1.915, 0.005), number('lower bound', 'Delta >= #', 1.838, 0.001), number('d = 3: upper bound', r'd = 3.*?Delta <= #', 1.6, 0.01), number('for 10 |p_c|', r'd = 3.*?, +Delta <= #', 1.65, 0.015)]),
    ('2', 'exponents/scan.py --run 2', [says('one minimum below lg S = 2, d = 2', 'minima below 100: 1')]),
    ('2', 'droplets/count/density.py {n}', [below('difference to the stored points', 'stored points: #', 1e-5)]),
    ('12', 'droplets/contact/excluded_volume.py --table', [below('series used in the calculations, %s constants, relative error' % k, 'in the calculations, %s: largest relative difference to this table #' % k, 0.03) for k in ('theory', 'measured')]
     + [below('d > 3, relative error', 'relative difference to the stored series #', 0.01), number('roughness of the walls, real part', 'd = 3 at the edge: #', 0.0925, 0.003), number('imaginary part', r'd = 3 at the edge: \S+ #', 0.104, 0.003)]),
    ('2', 'droplets/contact/hard_sphere_response.py', [number('C_v', r'orders: #', NUMBERS['ising2d']['Cv'], 0.001), number('c_2', r'by V/d_c\^2: #', -P['second_order']['c'][1], 0.005)]),
    ('2', 'droplets/contact/hard_sphere_response.py 3', [number('c_3', r'by V/d_c\^2: #', -P['second_order']['c'][2], 0.02)]),
    ('2', 'droplets/contact/droplet_tail.py', []),
    ('2', 'droplets/one_loop/determinant.py --check', [below('virial theorem', r'action - 1 = #', 1e-11)]),
    ('12', 'droplets/two_loop/flat_wall.py', [number('interface tension to two loops', r't_2 = #', 1.811798, 2e-6)]),
    ('12', 'droplets/two_loop/weight.py --run 3', [below('droplets in three dimensions, new and stored', 'stored value #', 1e-6)]),
    ('12', 'droplets/two_loop/weight.py --run 2', [below('droplets in two dimensions, new and stored', 'stored value #', 1e-6)]),
    ('2', 'droplets/two_loop/finite_size.py --run', [below('all points again, difference to the stored values', 'to the stored values #', 1e-3)]),
    ('2', 'droplets/three_loop/wall_on_circle.py --run', [below('all lengths again', 'stored X_3 #', 1e-7)]),
    ('2', 'droplets/three_loop/wall_on_sphere.py 4', [same('wall on a sphere again: X_2', r'X_2 = #,.*?stored #,', 2e-6)]),
    ('2', 'droplets/three_loop/weight.py --run 4', [same('droplet of radius 4 again: T_3', r'T_3 = #;   stored: .*?, #  ', 5e-4)]),
    ('2', 'droplets/three_loop/weight.py --momentum 1.8', [below('one graph of the complex droplet again', 'to the stored values #', 1e-7)]),
    ('2', 'droplets/three_loop/translations.py --run 2 wide', [below('one droplet with another condition again', 'difference of a graph #', 1e-5)]),
    ('2', 'dimensions/gap_exponent.py --all', [number('d = 2.5', r'2\.500.*?Delta = #', 1.65204, 2e-5)]),
    ('2', 'complex_temperature/fuzzy_sphere.py', [below('difference to Fock space', 'Fock space #', 1e-10)]),
    ('2', 'complex_temperature/exceptional_points.py sphere 11 24', [below('difference to the stored positions', 'stored positions: #', 1e-7)]),
    ('3', 'bubbles_and_mesons/spin_chain/false_vacuum.py --all', [below('amplitude of two bubbles, new and stored', 'to its maximum: #', 0.03), below('distances of the bubbles, new and stored', 'largest change #', 0.01)]),
    ('3', 'bubbles_and_mesons/spin_chain/true_vacuum.py --run', [below('record of the magnetization, new and stored', 'stored record #', 3e-5)]
     + [number('frequency %d of the new record' % (n + 1), r'of the magnetization:' + column(n), x, 1.5e-4) for n, x in enumerate(NUMBERS['spin_chain']['meson_energies']['0.75, 0.06'][:5])]),
    ('3', 'bubbles_and_mesons/spin_chain/distances.py --map', []),
    ('3', 'bubbles_and_mesons/spin_chain/magnetization.py --run 10 15 20', [below('exact magnetization, new and stored', 'stored values #', 1e-5)]
     + [number('gas of bubbles - exact, time %d' % x, r'difference\n(?:[^\n]*\n)*? %d' % x + column(2), 0, 1.1e-3) for x in (10, 15, 20)]),
    ('3', 'bubbles_and_mesons/field_theory/mesons.py --run', [below('masses of the mesons, new and stored', 'stored masses #', 1e-6)]),
    ('3', 'bubbles_and_mesons/field_theory/decay_rate.py --run', [below('both vacua at 18 fields, energy difference, new and stored', 'difference of eps #', 1e-7), below('rate', 'difference of the rate #', 1e-4)]),
    ('3', 'bubbles_and_mesons/phi4/walls.py --run', [below('spectra, new and stored', 'stored levels #', 1e-6)]),
    ('3', 'bubbles_and_mesons/phi4/two_bubbles.py --run', []),
    ('4', 'hard_cubes/hard_squares.py --compute', [says('coefficients of the pressure', 'equal', 4)]),
    ('4', 'hard_cubes/restricted_ensemble.py 8 10', [says('partition functions', 'stored polynomial: equal', 2)]),
    ('4', 'hard_cubes/zeros.py --compute', [below('all zeros again', 'stored ones: #', 1e-12)]),
    ('6', 'hard_bodies/ellipses.py --all', []),
    ('5', 'bethe_lattice/square_lattice.py --compute 20', []),
    ('12', 'simulation/analysis/finite_size.py', [number('ln mu', r'ln mu = #', 1.459, 0.001)]),
    ('12', 'simulation/analysis/tests.py', [number('chi^2 of the fit to the simulation', r'numbers, chi\^2 = #', 1234.6, 0.2), number('free scaling dimensions: sigma', r'all data: +Delta_sigma = #\(', 0.51828, 0.00024), number('epsilon', r'all data: .*?Delta_epsilon = #\(', 1.41266, 0.00013),
                                             number('calculated function inserted, rise of chi^2, magnetization', r'inserted, magnetization: .*?higher by #', 5.7, 0.2), number('all data', r'inserted, all data: .*?higher by #', 7.5, 0.2)]),
    ('12', 'simulation/analysis/local_taylor.py', []),
    ('12', 'simulation/analysis/make_table.py', []),
]
FIGURES = [('1', './papers/map.py', [])] + [(p.parent.name[0], './' + p.relative_to(ROOT).as_posix(), []) for p in sorted((ROOT / 'papers').glob('*/*.py'))]


def full_path(command):
    return command[2:] if command.startswith('./') else 'calculations/' + command


def execute(entry, n):
    _, command, checks = entry
    command = full_path(command).format(n=n)
    environment = {**os.environ, 'PYTHONUTF8': '1', 'MPLBACKEND': 'Agg', 'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1', 'MKL_NUM_THREADS': '1'}
    start = time.time()
    run = subprocess.run([sys.executable, '-B', *command.split()], cwd=ROOT, env=environment, capture_output=True, encoding='utf-8', errors='replace')
    log = BUILD / 'logs' / (re.sub(r'[^\w.-]+', '_', command) + '.txt')
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(run.stdout + run.stderr, encoding='utf-8', newline='\n')
    if run.returncode:
        results = [(False, 'the program stopped: %s' % (run.stderr.strip().split('\n') or ['?'])[-1])]
    else:
        results = [check(run.stdout) for check in checks]
    return command, time.time() - start, results


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument('--paper', default='', choices=['', *'1234567'], metavar='N')
    a.add_argument('--full', action='store_true')
    a.add_argument('--figures', action='store_true')
    a.add_argument('--only', default='')
    a.add_argument('--list', action='store_true')
    a.add_argument('-j', type=int, default=1)
    a = a.parse_args()
    n = a.j
    stages = [(FIGURES, n)] if a.figures else [(QUICK, n)]
    if a.full:                                                                      # programs that use n processes themselves run one after the other
        stages += [([x for x in FULL if '{n}' in x[1]], 1), ([x for x in FULL if '{n}' not in x[1]], n)]
    stages = [([x for x in entries if a.paper in x[0] and a.only in full_path(x[1])], jobs) for entries, jobs in stages]
    if a.list:
        return print('\n'.join('python ' + full_path(x[1]).format(n=n) for entries, _ in stages for x in entries))
    start, passed, failed = time.time(), 0, []
    for entries, jobs in stages:
        with ThreadPoolExecutor(jobs) as pool:
            for command, seconds, results in pool.map(lambda x: execute(x, n), entries):
                bad = [text for ok, text in results if not ok]
                passed += len(results) - len(bad)
                failed += [(command, text) for text in bad]
                print('%-74s %5.0f s   %s' % (command, seconds, 'FAILED' if bad else 'ok' if results else 'done'), flush=True)
                for ok, text in results:
                    print('      %s  %s' % ('agrees ' if ok else 'DIFFERS', text), flush=True)
    print('%d programs, %d comparisons agree, %d do not; %.0f s' % (sum(len(x) for x, _ in stages), passed, len(failed), time.time() - start))
    for command, text in failed:
        print('   !! %s: %s' % (command, text))
    return int(bool(failed))


if __name__ == '__main__':
    sys.exit(main())
