"""Critical droplets of metastable states, w = 10 ... 24: their number in the three-dimensional Ising model in a reversed field.

At zero field (density.py) droplets with w < 20 are not separated from the fluctuations of the phase.  Here the metastable phase is simulated in a field h' (barrier
w' = 12.5, 16, or 21: sets E, A, B) with the program small.c.  Coordinate q: half the deficit of magnetization in the largest cluster of negative blocks (blocks of
2.7 xi).  The histogram is flat in q; every other cluster is kept below q_cut = q*/2, q* = m (4 pi/3) R^3.  The distribution p_h(q) of the largest droplet, normalized to
the phase without one, gives the decay directly:

    2 V Im F(h) = (1/i) Int dq p_h(q)      along the vertical line through the minimum of p_h,
    ln p_h(q) = c_0 + (1/3) ln t + c_1 t + c_2 t^2 + c_3 t^3,      t = (q/q*)^(1/3),
    2 Im F = A(w) w^(8/3) e^(-w)/(2R)^3.

The integral depends neither on the scale of q nor on its noise.  It contains all critical droplets and not only the largest one: A(w) is the amplitude of
calculations/droplets/decay/imaginary_part.py.  calculations/yang_lee_edge/three_dimensions.py converts it into the density of single droplets.  Other fields h follow from the measured averages of
exp[(h - h') M] in every bin.

Data: data/droplet_count/small.npz, ln p_h(q) for 14 sets (four couplings, V = 60800 ... 2843264) with jackknife replicas, for three bounds q_cut.

    python calculations/droplets/count/small.py                       A(w) of the 14 sets, extrapolation to T_c, error budget (10 s)
    python calculations/droplets/count/small.py --input E 0.236025    input file for small.c and the command of a run -> build/droplet_count/
    python calculations/droplets/count/small.py --reduce FOLDER       distributions from the files of small.c, named <set>_<number>.fkh -> build/droplet_count/small.npz
"""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from critical_droplets.solver.inputs import DATA, output
from critical_droplets.solver.ising_lattice import SIGMA, magnetization

BARRIERS = {'E': (10, 11, 12, 13), 'A': (13, 14.5, 16, 17.5), 'B': (18, 20, 22, 24)}
BOUNDS = (0.4, 0.5, 0.65)                                                          # q_cut/q*
OMEGA = 0.832                                                                      # exponent of the corrections to scaling
PRIORS = dict(e2=0.1, d1=0.02, s=0.03, cross=1.5, n0=0.04, n1=0.08)
TERMS = {'1': lambda t: 1 + 0 * t, 'S': lambda t: t**2, 'V': lambda t: t**3, 'C': lambda t: t, 'i': lambda t: 1 / t}


def field(beta, w):
    return np.sqrt(4 * np.pi / 3 * SIGMA[beta][0]**3 / w) / magnetization(beta)


def radius(beta, w):
    return np.sqrt(3 * w / (4 * np.pi * SIGMA[beta][0]))


def critical_deficit(beta, w):
    return magnetization(beta) * 4 * np.pi / 3 * radius(beta, w)**3


# ------------------------------------------------------------------------------------------------------------------------------------- runs
RUNS = {'E': (12.5, 1.80, (10, 11, 12, 13, 14.5), 25.5, 10), 'A': (16., 1.62, (13, 14.5, 16, 17.5), 27., 13), 'B': (21., 1.50, (16, 18, 20, 22, 24), 30., 16)}
#       set: w', largest q/q*(w'), barriers of the target fields, size of the box in units of xi, w for the largest second cluster 0.8 q*(w)


def box(L):
    """nearly cubic helical box with V = nz b + r, b = ny a + s, |r|, |s| <= 2, a and b odd, V a multiple of 64"""
    best = (1e9,)
    for a in range(L - 4, L + 5):
        for ny in range(L - 4, L + 5) if a % 2 else ():
            for s in (0, 2, -2) if ny % 2 else (1, -1):
                b = ny * a + s
                for nz in range(L - 4, L + 5):
                    for r in (0, 1, -1, 2, -2):
                        V = nz * b + r
                        if V % 64 == 0:
                            best = min(best, ((abs(a / L - 1) + abs(ny / L - 1) + abs(nz / L - 1)) * 10 + abs(V / L**3 - 1) * 5 + 0.1 * abs(r) + 0.05 * abs(s), a, b, V))
    return best[1:]


def write_input(kind, beta):
    """input file of small.c; start weights from the stored distributions.  Returns the command of a run of two minutes"""
    w0, top, targets, size, wc = RUNS[kind]
    sigma, m, h = SIGMA[beta][0], magnetization(beta), field(beta, w0)
    xi, chi = np.sqrt(0.1029 / sigma), 4.77 * m**2 * (0.0975 / sigma)**1.5                              # estimates, set scales only
    L, y = int(np.ceil(size * xi)), chi * h / m
    a, b, V = box(L)
    blocks, mref = round(L / (2.7 * xi)), m * (1 - y - 3 * y**2 - 15 * y**3)
    edges = np.unique(np.round((int(top * critical_deficit(beta, w0)) + 1) * (np.arange(81) / 80)**1.5).astype(int))
    edges = np.concatenate([[0], edges[edges > 0.4 * mref * V / blocks**3]])                            # the smallest cluster is one block
    data, name = np.load(DATA / 'droplet_count' / 'small.npz'), '%s%06d' % (kind, round(beta * 1e6))
    i = int(np.argmin(np.abs(np.array(BARRIERS[kind]) - w0)))
    old, ln_p = data[name + '.edges'], data[name + '.ln_p'][1, i, 0]
    seen = np.isfinite(ln_p)
    g = np.interp((edges[1:] + edges[:-1]) / 2, ((old[1:] + old[:-1]) / 2)[seen], ln_p[seen]) + np.log(np.diff(edges))
    file = output('droplet_count/%s.g' % name)
    lines = ['%d %d %.17g %.17g %d' % (len(g), len(targets), mref * V, np.sqrt(chi * V), int(0.8 * critical_deficit(beta, wc)))] + ['%.17g' % -field(beta, w) for w in targets]
    file.write_text('\n'.join(lines + ['%d %.10g' % q for q in zip(edges, g)] + ['%d' % edges[-1]]) + '\n', newline='\n')
    sweeps = {0.236025: 6, 0.230002: 10, 0.226102: 16, 0.223952: 24}[beta]
    return 'BK_N=%d BK_MREF=%.10g build/small build/droplet_count/%s_000 3 %.17g %d %.17g build/droplet_count/%s.g %d 20 120 1 %d %d %d' % (blocks, mref, name, beta, L, -h, name, sweeps, a, b, V)


# ------------------------------------------------------------------------------------------------------ from the runs to the distributions
def read(path):
    """header, target fields, edges of the bins of q, weights g, sums[block, bin, class of the second cluster, column]"""
    raw = Path(path).read_bytes()
    h = json.loads(raw[:4096].decode())
    a, out = 4096, []
    for n, kind in ((h['nf'], '<f8'), (h['nb'] + 1, '<i8'), (h['nb'], '<f8')):
        out.append(np.frombuffer(raw[a:a + 8 * n], kind))
        a += 8 * n
    return h, *out, np.frombuffer(raw[a:], '<f8').reshape(h['nblk'], h['nb'], h['nq2'], 5 + h['nf'])


def combine(H, g):
    """histograms H of runs with the weights exp(-g) -> ln P (weighted histogram analysis, Newton iteration)"""
    seen = H.sum(0) > 0
    ln_w, total, N = -(g - g.max(1, keepdims=True))[:, seen], H.sum(0)[seen], H.sum(1)
    f, ln_N = np.zeros(len(H)), np.log(N)
    for _ in range(200):
        A = ln_w + (f + ln_N)[:, None]
        top = A.max(0)
        den = top + np.log(np.exp(A - top).sum(0))
        p = np.exp(A - den)
        d = np.zeros(len(f))
        d[1:] = np.linalg.lstsq((np.diag((p * total).sum(1)) - (p * total) @ p.T)[1:, 1:], (N - (p * total).sum(1))[1:], rcond=None)[0]
        f = f + d * min(1, 1.5 / max(np.abs(d).max(), 1e-300))
        if np.abs(d).max() < 1e-9:
            break
    A = ln_w + (f + ln_N)[:, None]
    top = A.max(0)
    ln_P = np.full(H.shape[1], -np.inf)
    ln_P[seen] = np.log(total) - top - np.log(np.exp(A - top).sum(0))
    return ln_P


def distribution(S, g, edges, cut, field_index):
    """ln p_h(q) of one droplet, all other clusters below q_cut"""
    H, width = S[..., 0], np.diff(edges)
    ln_P, counts = combine(H, g), H.sum(0)
    seen = counts > 0
    ln_E = np.log(np.maximum(S[..., 5 + field_index].sum(0) / np.maximum(counts, 1e-300), 1e-300))      # < exp[(h - h')(M - M_0)] > in the bin
    P = np.where(seen, np.exp(ln_P - ln_P[seen].max()), 0)
    phase = P * np.clip((cut - edges[:-1]) / width, 0, 1)                                              # states without a droplet
    ln_p = np.where(seen, ln_P - ln_P[seen].max() - np.log((phase * np.exp(ln_E)).sum()) + ln_E - np.log(width), -np.inf)
    # below q_cut 'the largest cluster is q' is stronger than 'all others are below q_cut': divide by the probability that the largest one is below q
    p = np.where(seen, np.exp(np.minimum(ln_p, 50)), 0) * width
    below = np.cumsum(p) - 0.5 * p
    return ln_p - np.where(edges[1:] <= cut, np.log(np.clip(below, 1e-12, 1)), 0), counts


def reduce(files, kind):
    """runs of one set -> stored arrays.  16 jackknife groups of runs; fewer than 16 runs: every half of a run is one group"""
    runs = [read(f) for f in files]
    head, targets, edges = runs[0][0], -runs[0][1], runs[0][2]
    beta = round(head['beta'], 6)
    if len(runs) >= 16:
        S, g = np.array([r[4].sum(0) for r in runs]), np.array([r[3] for r in runs])
        group = np.arange(len(runs)) % 16
    else:
        S, g = np.array([part.sum(0) for r in runs for part in np.split(r[4], 2)]), np.array([r[3] for r in runs for _ in range(2)])
        group = np.arange(len(S))
    ln_p, counts = [], []
    for bound in BOUNDS:
        for w in BARRIERS[kind]:
            c = int(np.clip(round(10 * bound * critical_deficit(beta, w) / head['n2cut']), 3, 10))      # classes of the second cluster in tenths of its largest value
            T, j = S[:, :, :c].sum(2), int(np.argmin(abs(targets - field(beta, w))))
            a = [distribution(T[k], g[k], edges, head['n2cut'] * c / 10, j) for k in [group >= 0] + [group != b for b in range(group.max() + 1)]]
            ln_p.append([v[0] for v in a])
            counts.append(a[0][1])
    shape = (len(BOUNDS), len(BARRIERS[kind]))
    return dict(run=np.array([beta, head['V'], len(runs), sum(r[0]['halftrips'] for r in runs)]), edges=edges, counts=np.array(counts, np.float32).reshape(*shape, -1),
                ln_p=np.where(np.isfinite(ln_p), ln_p, np.nan).astype(np.float32).reshape(*shape, group.max() + 2, -1))


# --------------------------------------------------------------------------------------------------------------- from the distributions to A(w)
def amplitude(ln_p, counts, edges, beta, V, w, terms='1SVC', lo=0.74, hi=1.30, degree=0):
    """A(w) from the integral over the saddle.  degree > 0: polynomial in q/q* around the minimum and steepest descent instead"""
    q, scale = (edges[:-1] + edges[1:] - 1) / 2, critical_deficit(beta, w)
    t, usable = (q / scale)**(1 / 3), np.isfinite(ln_p) & (counts > 50)
    norm = (2 * radius(beta, w))**3 / (V * w**(8 / 3) * np.exp(-w))
    if degree:
        x, x0, grid = t**3, 0.9, np.linspace(-0.4, 0.5, 901)
        for _ in range(12):
            s = (x > x0 * lo**3) & (x < x0 * hi**3) & usable
            c = np.polyfit(x[s] - x0, ln_p[s], degree, w=np.sqrt(np.minimum(counts[s], np.median(counts[s]))))
            e = grid[np.argmin(np.polyval(c, grid))]
            if abs(e) < 1e-3:
                break
            x0 += e / 2
        d = [np.polyval(np.polyder(c, j), e) for j in range(5)]
        return scale * np.exp(d[0]) * np.sqrt(2 * np.pi / d[2]) * (1 + d[4] / (8 * d[2]**2) - 5 * d[3]**2 / (24 * d[2]**3)) * norm
    s = (t > lo) & (t < hi) & usable
    weight, basis = np.sqrt(np.minimum(counts[s], np.median(counts[s]))), lambda t: np.stack([TERMS[k](t) for k in terms], -1)
    c = np.linalg.lstsq(basis(t[s]) * weight[:, None], (ln_p[s] - np.log(t[s]) / 3) * weight, rcond=None)[0]
    f = lambda t: basis(t) @ c + np.log(t) / 3
    grid = np.linspace(max(lo, 0.45), min(hi, t[s].max()), 600)
    x0, u = grid[np.argmin(f(grid))]**3, np.linspace(0, 8, 4001)
    return 2 * scale * np.trapezoid(np.exp(f((x0 + 1j * u)**(1 / 3))).real, u) * norm


def points(bound=0.5, **k):
    """ln A(w) of the 14 sets with covariance.  Errors besides the jackknife: form of ln p_h (independent), 1.5 per cent (common to a set)"""
    data, out = np.load(DATA / 'droplet_count' / 'small.npz'), []
    b = BOUNDS.index(bound)
    for name in sorted({n.split('.', 1)[0] for n in data.files}):
        beta, V, runs, trips = data[name + '.run']
        beta, w = round(float(beta), 6), np.array(BARRIERS[name[0]], float)
        ln_p, counts, edges = (data['%s.%s' % (name, q)] for q in ('ln_p', 'counts', 'edges'))
        ln_p, counts = ln_p[b].astype(float), counts[b].astype(float)
        y = np.log([[amplitude(r, counts[i], edges, beta, V, w[i], **k) for r in ln_p[i]] for i in range(len(w))])
        J = y[:, 1:] - y[:, 1:].mean(1, keepdims=True)
        C = (J.shape[1] - 1) / J.shape[1] * J @ J.T
        form = np.interp(w, [10, 11, 12, 13, 14.5, 30], [.12, .05, .035, .025, .015, .015])
        out.append(dict(name=name, beta=beta, V=int(V), runs=int(runs), trips=int(trips), w=w, y=y[:, 0], stat=np.sqrt(np.diag(C)), new=True, small=False,
                        covariance=0.9 * C + 0.1 * np.diag(np.diag(C)) + np.diag(form**2) + 0.015**2))
    return out


def large():
    """droplets at zero field"""
    P = json.loads((DATA / 'droplet_count' / 'points.json').read_text())['standard']
    return [dict(name=p['box'], beta=p['beta'], w=np.array(p['w']), y=np.array(p['ln_Ceff']), covariance=np.array(p['covariance']), new=False, small=p['small']) for p in P]


# ------------------------------------------------------------------------------------------------------------------------- extrapolation to T_c
NODES = np.array([10, 11, 12, 13, 14.5, 16, 17.5, 18, 20, 22, 24])
FORMS = {                                                                                              # ln of the amplitude as a function of w, and start values
    'free values': (lambda w, t: np.interp(w, NODES, t), [2.] * len(NODES)),
    'a1/w': (lambda w, t: t[0] + t[1] / w, [2.7, -4.]),
    '-(1/3) ln(w)/w + a1/w': (lambda w, t: t[0] - np.log(w) / (3 * w) + t[1] / w, [2.7, -4.]),
}
CORRECTIONS = ('e1', 'e2', 'd0', 'd1', 's', 'cross', 'n0', 'n1')


def at_zero_field(w, L):
    """ln of the amplitude of the density at zero field from the amplitude exp(L) of the decay in a field"""
    x = np.linspace(-0.62, 1.6, 1111)
    o, w = 1 + x, np.atleast_1d(w)
    v = w[:, None] / o**2
    E = w[:, None] * (1 - 2 * x) - v - 7 / 3 * np.log(o) + L(v)
    top = E.max(1)
    return top + np.log(np.trapezoid(np.exp(E - top[:, None]), x, axis=1)) + 0.5 * np.log(3 * w / np.pi)


def fit(P, form='free values', without=(), priors=None, omega=OMEGA):
    """least squares.  Lattice corrections as in fit.py; n0 + n1 (13/w - 0.75): common shift of the points in a field.  The form describes the amplitude in a field; for points at
    zero field (new = False) it is converted"""
    f, start = FORMS[form]
    priors, k, betas = {**PRIORS, **(priors or {})}, len(start), sorted({p['beta'] for p in P})
    names = [n for n in CORRECTIONS if n not in without and (n != 's' or any(p['small'] for p in P)) and (n[0] != 'n' or any(p['new'] for p in P))]
    q = np.array(start + [0.] * (len(names) + len(betas)))
    prior = np.diag([0.] * k + [priors[n]**-2 if n in priors else 0. for n in names] + [(SIGMA[b][0] / SIGMA[b][1])**2 for b in betas])
    for p in P:
        w, sigma = p['w'], SIGMA[p['beta']][0]
        x = sigma / 0.01
        c = dict(e1=x**(omega / 2) + 0 * w, e2=x**omega + 0 * w, cross=x**(omega / 2) / w, d0=-3 * w * sigma, d1=-3 * w * sigma * x**(omega / 2), s=float(p['small']) + 0 * w,
                 n0=float(p['new']) + 0 * w, n1=float(p['new']) * (13 / w - 0.75))
        p['X'], p['W'] = np.stack([c[n] for n in names] + [-3 * w * (b == p['beta']) for b in betas], 1), np.linalg.inv(p['covariance'])

    def model(p, t):
        L = lambda v: f(v, t)
        return L(p['w']) if p['new'] else at_zero_field(p['w'], L)

    def normal(q):
        chi2, N, g = q @ prior @ q, prior.copy(), -prior @ q
        for p in P:
            D = np.zeros((len(p['w']), k))
            for i in range(k):
                e = np.eye(k)[i] * 1e-3 * max(1, abs(q[i]))
                D[:, i] = (model(p, q[:k] + e) - model(p, q[:k] - e)) / (2 * e[i])
            X, r = np.hstack([D, p['X']]), p['y'] - model(p, q[:k]) - p['X'] @ q[k:]
            chi2, N, g = chi2 + r @ p['W'] @ r, N + X.T @ p['W'] @ X, g + X.T @ p['W'] @ r
        return chi2, N, g
    (chi2, N, g), damping = normal(q), 1e-3
    for _ in range(40):
        step = np.linalg.solve(N + damping * np.diag(np.diag(N)), g)
        new = normal(q + step)
        if np.isfinite(new[0]) and new[0] <= chi2 + 1e-9:
            done, q, (chi2, N, g), damping = chi2 - new[0] < 1e-6, q + step, new, max(damping / 10, 1e-10)
            if done:
                break
        else:
            damping = min(damping * 10, 1e8)
    cov = np.linalg.inv(N)
    return dict(form=form, t=q[:k], cov=cov[:k, :k], error=np.sqrt(np.diag(cov)), names=names, q=q, chi2=float(chi2), ndf=sum(len(p['w']) for p in P) - len(q) + int((np.diag(prior) > 0).sum()))


def variations(N):
    """classes of variations; the largest shift of each class enters the error"""
    move = lambda shift: [{**p, 'y': p['y'] + np.interp(p['w'], [10, 13, 14.5, 16, 17.5], shift)} for p in N]
    again = lambda **k: fit(points(**k))
    return {
        'form of ln p_h': [again(lo=0.68), again(lo=0.80, hi=1.35), again(terms='1SV', lo=0.76, hi=1.25), again(terms='1SVCi', lo=0.68), again(degree=4, lo=0.80, hi=1.22)],
        'bound of the other clusters': [again(bound=b) for b in (0.4, 0.65)],
        'size of the blocks': [fit(move(s)) for s in ((.050, .027, .013, 0, 0), (-.052, -.045, -.033, -.006, 0))],                                        # measured shifts for 2.0 and 3.4 xi
        'lattice corrections': [fit(N, without=('cross',)), fit(N, priors=dict(e2=0.2, cross=3.0, d1=0.04)), fit(N, omega=0.80), fit(N, omega=0.86)],
    }


if __name__ == '__main__':
    if '--input' in sys.argv:
        k = sys.argv.index('--input')
        sys.exit(print(write_input(sys.argv[k + 1], float(sys.argv[k + 2]))))
    if '--reduce' in sys.argv:
        folder, out = Path(sys.argv[sys.argv.index('--reduce') + 1]), {}
        for name in sorted({f.stem.rsplit('_', 1)[0] for f in folder.glob('*.fkh')}):
            for key, v in reduce(sorted(folder.glob(name + '_*.fkh')), name[0]).items():
                out['%s.%s' % (name, key)] = v
        np.savez_compressed(output('droplet_count/small.npz'), **out)
        sys.exit()
    N = points()
    print('A(w) on the lattice (statistical error)')
    for p in sorted(N, key=lambda p: -p['beta']):
        print('   beta = %.6f, V = %7d, %2d runs   ' % (p['beta'], p['V'], p['runs']) + '  '.join('w = %g: %.2f(%.2f)' % (w, np.exp(y), np.exp(y) * e) for w, y, e in zip(p['w'], p['y'], p['stat'])))
    g, W = fit(N), NODES[:7]
    k = len(W)
    shift = {name: np.array([np.abs(q['t'] - g['t'])[:k] for q in c]).max(0) for name, c in variations(N).items()}
    total = np.sqrt(g['error'][:k]**2 + sum(s**2 for s in shift.values()))
    print('extrapolation to T_c, chi^2 = %.1f/%d' % (g['chi2'], g['ndf']))
    print('%-32s' % 'w' + ''.join('%11g' % w for w in W))
    print('%-32s' % 'A(w)' + ''.join('%11.2f' % x for x in np.exp(g['t'][:k])))
    for name, s in {'error of the fit': g['error'][:k], **shift, 'total': total}.items():
        print('   %-29s' % name + ''.join('%9.1f %%' % (100 * x) for x in s))
