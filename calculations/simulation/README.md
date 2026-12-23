# Simulation of the equation of state

The scaling function of the Ising class and its universal ratios, from three lattice models. The binned data are in [data/simulation](../../data/simulation), the result is [table.json](../../data/simulation/table.json).

## Models

Blume–Capel model on the simple cubic lattice with the weight

$$\exp\Big(\beta\sum_{\langle xy\rangle}s_xs_y-D\sum_xs_x^2+h\sum_xs_x\Big),\qquad s_x\in\lbrace -1,0,1\rbrace.$$

| | $\beta_c$ | source |
|---|---|---|
| $D=0.655$, leading correction to scaling suppressed | 0.387721735(25) | M. Hasenbusch, Phys. Rev. B 82, 174433 (2010) |
| $D=1.15$ | 0.4756110(2) | the same |
| spin-1/2 Ising model ($D=-40$ in the program) | 0.221654626(5) | A. M. Ferrenberg, J. Xu, D. P. Landau, Phys. Rev. E 97, 043301 (2018) |

$t=\beta_c-\beta$.

## Program

[bcmc.c](bcmc.c): checkerboard heat bath over the three spin states with AVX2 vectors, and Swendsen–Wang clusters of the nonzero spins with the ghost spin summed out. At $z\le-2$ and on the coexistence curve only the heat bath is used, from an ordered start. It needs Linux and a processor with AVX2.

```sh
mkdir -p build && gcc -std=gnu99 -O3 -mavx2 -mbmi2 -mfma -funroll-loops calculations/simulation/bcmc.c -o build/bcmc -lm
python calculations/simulation/exact_small_torus.py build/bcmc
```

The second command compares 45 cumulants on a torus of 64 sites with exact values. Each run writes a header and one record of 36 sums per bin, documented in the source.

## Runs

The points lie on lines of constant $z=th^{-1/\Delta}$, 35 values for $D=0.655$ and 11 for each of the other models, including the two limits $h\to0$. On each line the correlation length is about 3, 4, 5.2, 7, and 10 lattice spacings, on lattices with $L=44$, 56, 72, 96, and 128. Points at $\xi=4$ with $L=28$ to 80 measure the finite-size effects. There are 20490 independent runs with 3900 hours of single hardware threads in total. The files `blocks_*.npz` contain four blocks per run.

## Analysis

```sh
python calculations/simulation/analysis/make_table.py      # 9 min on one core; writes build/simulation/table.json and compares it with data/simulation/table.json
python calculations/simulation/analysis/finite_size.py     # finite-size effect: exact one-particle formula against the lattices L = 36 to 80
python calculations/simulation/analysis/tests.py           # 1 min: energy and specific heat, free scaling dimensions, calculated equation of state in the place of the polynomial
```

* The scaling function is a polynomial with ten Chebyshev coefficients in the coordinates of the linear model. It assumes only the analytic properties of $M$. The corrections to scaling are included to second order in the leading amplitude, and the nonlinear scaling fields and the analytic background are included with free coefficients ([jointfit.py](analysis/jointfit.py), [eosfit.py](analysis/eosfit.py)).
* The finite-size effect of the cumulants in the ordered phase follows from the contribution of one particle that winds around the torus. Only its mass is fitted ([finite_size.py](analysis/finite_size.py)).
* Statistical errors: 400 bootstrap replicas of the whole fit. Systematic errors: other orders and representations, other selections of data, the errors of $\beta_c$, and half of the finite-size correction ([make_table.py](analysis/make_table.py)).
* Independent checks without a global representation: [local_taylor.py](analysis/local_taylor.py), [local_ends.py](analysis/local_ends.py), [local_all.py](analysis/local_all.py).
