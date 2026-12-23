"""Weight of a critical droplet in three dimensions to three loops.

The activity of the critical droplets is Y = i C(w) w^(8/3) e^(-w).  At a fixed tension s = Sigma xi^2

    ln C(w) = 4 pi s T_0(x) + T_1(x) - (7/6) ln(4 pi s) + T_2(x)/(4 pi s) + T_3(x)/(4 pi s)^2,        x = 16 pi s/(3 w).

The first three functions are those of two_loop/finite_size.py.  T_3 follows from the graphs X_3 of three-loop order (graphs.py, tetrahedron.py), calculated for droplets of eight radii between 4 and 9.5 correlation lengths,
and from the renormalization to three loops (conversion.py).  Its form is that of the expansion for thin walls,

    T_3(x) = c_0 + c_1 x + c_2 x^2 + c_3 x^2 ln x,        0.04 < x < 0.20,

which covers the barriers from 9 to 40 at the tension of the magnet.  The coefficients are strongly correlated; the errors of T_3 itself are printed.  The series decreases slowly.  The omitted orders are estimated from the
ratio of its terms and from the same expansion of the inverse coupling.

At complex field the droplet and its barrier are complex.  Three droplets were calculated directly and are compared with the continuation of T_3.  Their barriers at the tension of the magnet are 13.5 exp(0.2 i), 13.5 exp(0.37 i),
and 12.6 exp(0.45 i).  Their uncertainty is that of the tetrahedron, whose harmonics end at a momentum kappa: it was calculated up to kappa = 4.5 and is extrapolated to large kappa.

    python calculations/droplets/three_loop/weight.py                  2 s: T_3 from the stored droplets, ln C(w) for barriers between 10 and 40, complex barriers, tension of the wall from the droplets alone
    python calculations/droplets/three_loop/weight.py --run 4          9 min: one droplet again (radius 9.5: 45 min), written to build/three_loop
    python calculations/droplets/three_loop/weight.py --complex 13.5 0.2          45 min: one complex droplet again, |w| and phase of w
    python calculations/droplets/three_loop/weight.py --momentum 1.8              4 min: the tetrahedron of the first complex droplet again for one of the momenta 1.8, 2.4, 2.7, 3.1, 3.5, 4.5 (4.5: 80 min)
    python calculations/droplets/three_loop/weight.py --momentum 2.7 0.37         7 min: the same for another phase, 0.37 or 0.45, and the momenta 2.7, 3.1, 3.5, 4.5
"""
import json
import sys
import time
import warnings
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from calculations.droplets.three_loop.conversion import T3, higher_orders
from calculations.droplets.three_loop.graphs import three_loop
from calculations.droplets.three_loop.tetrahedron import Tetrahedron, limits
from calculations.droplets.two_loop import graphs
from calculations.droplets.two_loop.finite_size import fitted, ln_C_eff, with_size
from calculations.droplets.two_loop.waves import Phi4Droplet, Waves
from calculations.droplets.two_loop.weight import T1, T2, pi
from critical_droplets.solver.inputs import DATA, NUMBERS, low_priority, output

FOLDER = DATA / 'three_loop'
TERMS = {'1, x, x^2, x^2 ln x': (0, 1, 2, 'ln'), '1, x, x^2': (0, 1, 2), '1, x, x^2, x^3': (0, 1, 2, 3)}
FORM = '1, x, x^2, x^2 ln x'
POLE = -(3 * T2 + 3 * T1**2 - 6 * T1 + 3) / (2 * pi), 20 / 3 + 3 * np.log(3)        # 1/e^2 in X_2 and in ln|det'|
MISSING = [10, 13, 16, 20, 25, 40], [0.27, 0.17, 0.14, 0.12, 0.10, 0.07]            # estimate of the omitted orders in ln C(w)


def load(name):
    return [json.loads(line) for line in open(FOLDER / name, encoding='utf-8')]


def basis(x, form=FORM):
    return np.stack([x**2 * np.log(x) if t == 'ln' else x**float(t) if t else 1 + 0 * x for t in TERMS[form]], -1)


def third(r, t3=T3[0]):
    """T_3 of a stored droplet"""
    return higher_orders(r['x'], r['h'], r['L'], r['X2'], r['sum'] + r['tetrahedron']['4,5'], t3)[1]


def points_and_errors(rows):
    """x, T_3, and its error without that of the interface tension:  difference between two extrapolations of the tetrahedron"""
    six = lambda r: max(abs(r['tetrahedron']['4,5'] - r['tetrahedron']['3,4']), 3e-5)
    return np.array([r['x'] for r in rows]), np.array([third(r) for r in rows]), np.array([(8 * pi / 3) ** 2 * six(r) + 0.002 for r in rows])


def fit(x, y, error, form=FORM):
    """coefficients, covariance, chi^2"""
    M = basis(x, form) / error[:, None]
    c = np.linalg.lstsq(M, y / error, rcond=None)[0]
    return c, np.linalg.inv(M.T @ M), ((M @ c - y / error) ** 2).sum()


def slope_of_tension(x, series):
    """dT_3/dT_3(tension) = 4/x - T_0 + 2x dT_0/dx, exact"""
    step = 1e-4
    T0 = lambda x: series[0](x).real
    return 4 / x - T0(x) + x * (T0(x * (1 + step)) - T0(x * (1 - step))) / step


# ------------------------------------------------------------------------------------------------------------------------------------------ new droplets
def smooth(E, y, n):
    """derivatives 0 ... n at the middle one of five points, from the polynomial through them"""
    scale = E[-1] - E[0]
    c = np.linalg.solve(np.vander((E - E[2]) / scale, 5, increasing=True), y)
    return [c[k] * np.prod(np.arange(1, k + 1)) / scale**k for k in range(n + 1)]


def local_functions(droplets, waves, **sunset):
    """energy h, ln|det'|, X_2, and their derivatives with respect to e^2 from five droplets of neighboring sizes; what diverges for e -> 0 is separated"""
    E, h, slope, L, X = [], [], [], [], []
    for bg in droplets:
        g, w = bg.g, Waves(bg, waves)
        volume = 4 * pi * (g.quad(g.r**2 * (bg.f - bg.f_out)) + (g.edges[0] ** 3 / 3 * (bg.f_in - bg.f_out) if g.edges[0] > 0 else 0))
        E.append(bg.eps**2)
        h.append(bg.S / (32 * pi / 9))
        slope.append(-volume / (18 * bg.eta) / (32 * pi / 9))
        L.append(w.lndet(absneg=True))
        X.append(graphs.two_loop(bg, waves, **sunset)['X'])
    E, e = np.array(E), E[2]
    h1, h2, h3 = smooth(E, np.array(slope) + 1 / E**2, 2)
    _, L1, L2 = smooth(E, np.array(L) - POLE[1] / E + 2 / 3 * np.log(E), 2)
    X0, X1 = smooth(E, np.array(X) - POLE[0] / E, 1)
    out = dict(x=e, h=[h[2], h1 - 1 / e**2, h2 + 2 / e**3, h3 - 6 / e**4], L=[L1 - POLE[1] / e**2 - 2 / (3 * e), L2 + 2 * POLE[1] / e**3 + 2 / (3 * e**2)], X2=[X[2], X1 - POLE[0] / e**2])
    return out if np.iscomplexobj(E) and abs(E.imag).max() > 0 else {k: np.real(v).tolist() for k, v in out.items()}


def droplet(R, cutoffs):
    """everything for one droplet of the radius R"""
    waves = int(max(500, 130 * R))
    out = local_functions([Phi4Droplet(R * (1 + 0.03 * k), d=3, plen=1.5) for k in range(-2, 3)], waves, n_rho=12)
    terms, _, _ = three_loop(Phi4Droplet(R, d=3, plen=1.5, Lw=36.0), int(max(600, 240 * R)), largest=int(max(70, 18 * R)), Lout=17.0, reach=17.0)
    six, _ = Tetrahedron(Waves(Phi4Droplet(R, d=3, plen=1.5), 200)).run(cutoffs)
    return dict(R=R, **out, graphs={k: float('%.8g' % v) for k, v in terms.items()}, sum=float(sum(terms.values())), cutoffs=list(cutoffs), tetrahedron={','.join(map(str, k)): float(v) for k, v in six.items()})


def complex_droplet(x, cutoffs):
    """T_3 for complex x, directly"""
    middle = with_size(x)
    steps = [middle.moved(0.03 * k * middle.R) if k else middle for k in range(-2, 3)]
    out = local_functions([d.bg for d in steps], int(max(500, 130 * middle.bg.Rr)), n_rho=14, n_rp=12, dr=1.8, out_len=1.25, n_out=10, n_ang=20)
    waves = int(240 * middle.bg.Rr)
    terms, _, w_ = three_loop(middle.bg, waves, largest=int(max(70, 18 * middle.bg.Rr)), n_out=10, out_len=2.0, reach=17.0, Lout=17.0, lines=dict(n_out=10, out_len=1.5))
    six, _ = Tetrahedron(w_, n_out=7, out_len=2.0).run(cutoffs)
    return higher_orders(out['x'], out['h'], out['L'], out['X2'], sum(terms.values()) + six[4, 5])[1]


def tetrahedra(phase):
    """the tetrahedron of a complex droplet at several momenta: values of the two forms, momenta, and the measure of the last integral"""
    q = np.load(FOLDER / 'complex_tetrahedron.npz')
    return {k: q['%s_%g' % (k, phase)] for k in ('cutoffs', 'values', 'kappa', 'measure')}


def high_momenta(p):
    """T_3 of the complex droplet p from the tetrahedron at higher momenta:  (momenta, powers of 1/kappa in the extrapolation, T_3)"""
    q, out = tetrahedra(p['phase']), []
    for first, powers in ((3.1, (4, 5)), (3.1, (3, 4)), (2.7, (4, 5, 6))):
        k = q['cutoffs'] >= first
        t = limits(q['values'][:, k], q['kappa'][k], q['measure'], (powers,))[powers]
        out.append((q['cutoffs'][k], powers, complex(*p['T3']) + (8 * pi / 3) ** 2 * (t - complex(*p['tetrahedron']))))
    return out


if __name__ == '__main__':
    warnings.simplefilter('ignore', RuntimeWarning)
    rows, points = load('droplets.jsonl'), load('complex.jsonl')
    if '--run' in sys.argv:
        low_priority()
        R, start = float(sys.argv[sys.argv.index('--run') + 1]), time.time()
        old = next((r for r in rows if r['R'] == R), None)
        new = droplet(R, old['cutoffs'] if old else (2.0, 2.7, 3.5))
        output('three_loop/droplet_%g.json' % R).write_text(json.dumps(new) + '\n', encoding='utf-8')
        print('R = %g, x = %.5f:  X_3 = %.6f + %.6f (tetrahedron), T_3 = %.4f;   stored: %s   (%.0f s)' % (
            R, new['x'], new['sum'], new['tetrahedron']['4,5'], third(new), '%.6f + %.6f, %.4f' % (old['sum'], old['tetrahedron']['4,5'], third(old)) if old else '-', time.time() - start))
        sys.exit()
    if '--complex' in sys.argv:
        low_priority()
        i, start = sys.argv.index('--complex'), time.time()
        size, phase = map(float, sys.argv[i + 1:i + 3])
        old = next((p for p in points if (p['w'], p['phase']) == (size, phase)), None)
        x = complex(*old['x']) if old else 16 * pi * NUMBERS['barrier']['Sigma_xi2'][0] / (3 * size * np.exp(1j * phase))
        t = complex_droplet(x, old['cutoffs'] if old else (2.0, 2.7, 3.5))
        print('w = %g exp(%g i), x = %s:  T_3 = %s;   stored: %s   (%.0f s)' % (size, phase, np.round(x, 5), np.round(t, 4), np.round(complex(*old['T3']), 4) if old else '-', time.time() - start))
        sys.exit()
    if '--momentum' in sys.argv:
        low_priority()
        cutoff, phase = (list(map(float, sys.argv[sys.argv.index('--momentum') + 1:])) + [0.2])[:2]
        start, old = time.time(), tetrahedra(phase)
        bg = with_size(complex(*next(p for p in points if p['phase'] == phase)['x'])).bg
        values, _, measure = Tetrahedron(Waves(bg, int(240 * bg.Rr)), n_out=7, out_len=2.0).pieces((cutoff,))
        k = np.flatnonzero(old['cutoffs'] == cutoff)
        print('tetrahedron at the momentum %g: the two forms %s, %s;   largest difference to the stored values %s   (%.0f s)' % (
            cutoff, *(np.round(measure @ v[0], 6) for v in values), '%.0e' % abs(values[:, 0] - old['values'][:, k[0]]).max() if k.size else '-', time.time() - start))
        sys.exit()

    x, y, error = points_and_errors(rows)
    c, covariance, chi2 = fit(x, y, error)
    series, used = fitted(), json.loads((FOLDER / 'function.json').read_text(encoding='utf-8'))
    total = lambda z: np.sqrt(np.einsum('...i,ij,...j->...', basis(z), covariance, basis(z)) + (slope_of_tension(z, series) * T3[1]) ** 2)
    print('  R      x         T_3 of the droplet   error without, with the tension    function')
    for r, a, b, e in zip(rows, x, y, error):
        print('  %-5g  %.5f   %+.4f               %.3f    %.3f                      %+.4f' % (r['R'], a, b, e, np.hypot(e, abs(slope_of_tension(a, series)[0]) * T3[1]), (basis(np.array(a)) @ c)))
    print('T_3(x) = %.4f %+.3f x %+.2f x^2 %+.2f x^2 ln x,   chi^2 = %.1f for %d degrees of freedom;   largest difference to the stored function %.0e' % (*c, chi2, len(x) - len(c), abs(basis(x) @ (c - used['c'])).max()))
    zero, s = [fit(x[m], y[m], error[m], f)[0][0] for m in (x < 1, x < 0.17) for f in TERMS], NUMBERS['barrier']['Sigma_xi2'][0]
    print('T_3(0) = %s in the forms %s' % (', '.join('%+.2f' % v for v in zero), '; '.join(TERMS)))
    two, three = ln_C_eff(1e5, s, series)[:, 0].real, np.array([min(zero), np.mean(zero), max(zero)]) / (4 * pi * s) ** 2
    print('C for large barriers, s = %.4f: %.1f to two loops, %.1f(%.1f) to three loops' % (s, np.exp(two.sum()), np.exp(two.sum() + three[1]), np.exp(two.sum()) * (np.exp(three[2]) - np.exp(three[0])) / 2))

    free, bend = [], np.array([third(r, T3[0] + 1) - third(r) for r in rows])      # the tension from the droplets alone:  what diverges for x -> 0 must cancel
    for largest in (0.21, 0.17):
        for form in TERMS:
            m = x <= largest
            M = np.concatenate([basis(x, form), -bend[:, None]], 1)[m] / error[m, None]
            free.append((T3[0] + np.linalg.lstsq(M, (y / error)[m], rcond=None)[0][-1], np.linalg.inv(M.T @ M)[-1, -1] ** 0.5, ((M @ np.linalg.lstsq(M, (y / error)[m], rcond=None)[0] - (y / error)[m]) ** 2).sum()))
    print('interface tension from the droplets alone: T_3 = %s;   wall on a sphere %.4f(%.0f)' % (', '.join('%.4f(%.0f)' % (a, 1e4 * b) for a, b, _ in free), T3[0], 1e4 * T3[1]))

    print('\ns = %.4f     energy     one loop   two loops   three loops       ln C(w): one loop   two loops   three loops   omitted orders    C(w): one loop   two loops   three loops' % s)
    for w in (10, 12, 13, 14.5, 16, 20, 24, 25, 40):
        z, Y = np.array(16 * pi * s / (3 * w)), 4 * pi * s
        a, b, d = ln_C_eff(w, s, series)[:, 0].real
        t, missing = basis(z) @ c / Y**2, float(np.interp(1 / w, 1 / np.array(MISSING[0][::-1]), MISSING[1][::-1]))
        print('w = %-5g    %.3f      %+.3f     %+.3f      %+.3f(%.3f)     %.3f                %.3f       %.3f         %.2f              %.1f              %.1f        %.1f(%.1f)' % (
            w, a, b, d, t, float(total(z)[0]) / Y**2, a + b, a + b + d, a + b + d + t, missing, np.exp(a + b), np.exp(a + b + d), np.exp(a + b + d + t), np.exp(a + b + d + t) * np.hypot(missing, float(total(z)[0]) / Y**2)))
    size, edge = np.linspace(10, 60, 201), 13.1 * np.exp(2j * pi * (NUMBERS['ising3d']['Delta'] - 1.5))
    short = lambda w: 16 * np.exp(-6 / w - ln_C_eff(w, s, series)[:, 0].sum(0) - basis(np.array(16 * pi * s / (3 * w))) @ c / (4 * pi * s) ** 2)
    print('C(w) = 16 exp(-6/w): deviation at most %.1f %% for w between 10 and 60, %.1f %% at the edge, w = 13.1 exp(%.2f i)' % (100 * max(abs(short(w) - 1) for w in size), 100 * abs(short(edge) - 1), np.angle(edge)))
    show = lambda t: '%.3f %+.3f i' % (t.real, t.imag)
    print('\ncomplex barriers       T_3 of the droplet   continued function   difference           momenta in the tetrahedron')
    for p in points:
        t, f = complex(*p['T3']), basis(np.array(complex(*p['x']))) @ c
        print('w = %.1f exp(%.2f i)   %s      %s      %+.3f %+.3f i      %s' % (p['w'], p['phase'], show(t), show(f), (t - f).real, (t - f).imag, ', '.join('%g' % k for k in p['cutoffs'])))
    for p in sorted(points, key=lambda p: p['phase']):
        print('w = %.1f exp(%.2f i), higher momenta:' % (p['w'], p['phase']))
        values, z = high_momenta(p), np.array(complex(*p['x']))
        for momenta, powers, t in values:
            print('   T_3 = %s   momenta %s, powers %s of 1/kappa' % (show(t), ', '.join('%g' % k for k in momenta), ', '.join(map(str, powers))))
        print('   mean %s,  continued function %s, its error %.3f' % (show(np.mean([t for *_, t in values])), show(basis(z) @ c), abs(basis(z).conj() @ covariance @ basis(z)) ** 0.5))
