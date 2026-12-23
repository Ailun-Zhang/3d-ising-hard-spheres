# The 3D Ising Critical Point from Hard Spheres

Alan Zhang, 2026 · [PDF](Zhang_3D_Ising_critical_point_from_hard_spheres.pdf) (CC BY 4.0) · [doi:10.5281/zenodo.25534626](https://doi.org/10.5281/zenodo.25534626) · [all papers](../../README.md#the-papers)

At complex field the critical droplets of a magnet are a gas of hard spheres, and the critical point of this gas gives the critical exponents of the three-dimensional Ising model without any measured input.

```bibtex
@misc{Zhang2026HardSpheres,
  author = {Zhang, Alan},
  title  = {The {3D} {Ising} Critical Point from Hard Spheres},
  year   = {2026},
  doi    = {10.5281/zenodo.25534626}
}
```

## Start here

In the root of the repository, with plain Python:

```sh
python one_line.py
```

```text
gap exponent                      sharp walls   finite droplets   known
two dimensions,   hard disks         1.903          1.874          1.875
three dimensions, hard spheres       1.575          1.564          1.5635
```

The program solves the equation $\mathrm iCw^{8/3}\mathrm e^{-w}=-0.1288$. On the left stands the activity of the droplets with the barrier $w$, on the right the critical activity of hard spheres. The phase of $w$ gives the gap exponent, $\Delta=\frac32+\arg w/2\pi$. This holds for large droplets, whose walls are sharp. In the second column the weight and the contact distance are those of finite droplets, calculated in field theory. With the constants of the contact distance that have been measured in the Ising model, the last value is 1.563.

The complete conditions give both exponents:

```sh
pip install -r requirements.txt
python calculations/exponents/direct.py          # d = 3, 1 min; "direct.py 2" for two dimensions, 15 s
```

```text
                                               this solution   mean over the orders 14 to 26   known
   gap exponent Delta                          1.5627          1.5627(47)                    1.5635
   exponent beta of the magnetization          0.3275          0.3276(69)                    0.3264
   nu = (Delta + beta)/d                       0.6301          0.6301(8)                     0.6300
   universal barrier a of a droplet            0.1011          0.1015(110)                   0.1002
```

The programs reproduce the printed exponents within one unit of the last digit, and their errors within two.

## What goes in

No input is measured in a magnet, neither in an experiment nor in a simulation of the Ising model. This is the complete list:

| Input | Where it comes from | For $d=3$ | Check |
|---|---|---|---|
| Critical point of hard spheres | forty coefficients of the pressure: ten from the known virial coefficients, the others from integrals over hard spheres. Each coefficient is interpolated in $d$ through its values for $d=0$ to 6 | $Y_{\rm c}=-0.1288$, $p_{\rm c}=-0.2198$, $A_p/[\Gamma(-1-\sigma)p_{\rm c}]=0.90$ | [hard_spheres.py](../../calculations/dimensions/hard_spheres.py) |
| Exponent $\sigma$ of the Yang–Lee edge | exact for $d=2$; for $d=3$ a quantum spin model in an imaginary field on the [fuzzy sphere](https://arxiv.org/abs/2505.06369). With exact values and loop expansions alone it is 0.0757, and $\Delta$ changes by 0.0002 | 0.0772 | [direct.py](../../calculations/exponents/direct.py) `3 --sigma 0.0757` |
| Weight of one droplet | $\varphi^4$ theory: three loops for $d=3$; in the other dimensions one loop, with the known terms of the second below $d=3$ and an estimate of it above. For $d=2$ the constant and the first correction in $1/w$ are known | $C(13)=10.4$ | [three_loop/weight.py](../../calculations/droplets/three_loop/weight.py), [inputs.py](../../calculations/exponents/inputs.py) |
| Interface tension in this weight | the barrier, which is an unknown of the equations, and the coupling 14.2(4), the zero of the three-loop [beta function](https://doi.org/10.1016/0550-3213%2896%2900424-5) | $\Sigma\xi^2=0.103$ | [inputs.py](../../calculations/exponents/inputs.py) |
| Contact distance. Only the pressure of the gas before the edge contains it | attraction of two walls in $\varphi^4$ theory, amplitude to one loop; for $d=2$ the masses of the mesons. With $d_{\rm c}=2R$, as for sharp walls, $\Delta$ changes by 0.0005 | $(d_{\rm c}/2R)^3=2.19\mathrm e^{-0.76\mathrm i}$ at the edge | [excluded_volume.py](../../calculations/droplets/contact/excluded_volume.py) `--table`, [direct.py](../../calculations/exponents/direct.py) `3 --sharp` |
| Its fluctuations at the edge | the same masses for $d=2$, where they change the two ratios by 3 to 4 %. Left out for $d\ge3$ | none | [inputs.py](../../calculations/exponents/inputs.py) |
| Form of the equation of state | exact conditions: $M$ is analytic in the field at coexistence and in the temperature at $T_{\rm c}$, and has no square root at the edge | as many coefficients as conditions | [solve.py](../../calculations/exponents/solve.py) |

The exponents of the bootstrap, the measured barrier 0.1002(3), and the droplets counted in the Ising model serve for comparison. The constants of the contact distance have also been measured in magnets. With them $\Delta$ would be lower by 0.0006, which is part of the error: [direct.py](../../calculations/exponents/direct.py) `3 --measured`. The order of the polynomials and the weights of the four equations are choices. Their effect is part of the error as well: [errors.py](../../calculations/exponents/errors.py).

## From the paper to the programs

Run all commands from the root of the repository, after `pip install -r requirements.txt`. The figure programs write to `build/papers/1_ising_from_hard_spheres/`.

| In the paper | Program | Value to expect | Time |
|---|---|---|---|
| Fig. 1, droplets and the two routes | [fig1_mechanism.py](fig1_mechanism.py) | drawing | 2 s |
| Eq. (1), one line for the gap exponent | [one_line.py](../../one_line.py) `--more` | $\Delta=1.575$, with $C=10$ and $30$ 1.579 and 1.570 | 1 s |
| ... with finite droplets | [one_line.py](../../one_line.py) `--more` | 1.564(4) in three dimensions, 1.874 in two | 1 s |
| Theorem on the decay, under the conditions (9) | formal proof: [DecayEquationOfState.lean](../../lean/CriticalDroplets/DecayEquationOfState.lean) | `decay_determines_equation_of_state` | |
| Eqs. (5), (6), stationary regions and their gas | formal proofs: [Alexandrov.lean](../../lean/CriticalDroplets/Alexandrov.lean), [HardSpheres.lean](../../lean/CriticalDroplets/HardSpheres.lean), [ContactDistance.lean](../../lean/CriticalDroplets/ContactDistance.lean) | premises in [lean/README.md](../../lean/README.md) | |
| $C=17$ from field theory, Eq. (15); $16(3)$ to three loops | [two_loop/weight.py](../../calculations/droplets/two_loop/weight.py), [three_loop/weight.py](../../calculations/droplets/three_loop/weight.py) | two-loop term $-0.0141/s$ of $\ln C$, $C=17.0$; three loops 15.7(2.4) | 15 s, 2 s |
| $C=15(2)$ from a count of droplets | [count/fit.py](../../calculations/droplets/count/fit.py) | 14.9(1.9), and $C(13)=9.1(8)$ | 1 s |
| $Y_{\rm c}=-0.1288$, critical hard spheres and disks | [cluster_series.py](../../calculations/yang_lee_edge/cluster_series.py) | $Y_{\rm c}=-0.12879(2)$, $p_{\rm c}/Y_{\rm c}=1.707$; disks $-0.19457(2)$, 1.955 | 1 s |
| Eq. (7), two dimensions | [one_line.py](../../one_line.py) | 1.903 | 1 s |
| ... with the masses of the mesons | [gap_exponent.py](../../calculations/bubbles_and_mesons/field_theory/gap_exponent.py) | 1.874 | 1 s |
| Further critical points of the gas, $d=2$ | [two_dimensions.py](../../calculations/yang_lee_edge/two_dimensions.py) | six points, within 0.3 % | 2 s |
| Fig. 2, pressure against activity, nothing adjusted. Known exponents and barrier; $d=3$: contact distance with the constants measured in magnets | [fig2_pressure.py](fig2_pressure.py), [pressure_curve.py](../../calculations/yang_lee_edge/pressure_curve.py), `--all` for all orders | at the edge $p/p_{\rm c}=1.045\mathrm e^{-0.11\mathrm i}$ in two dimensions and $1.035\mathrm e^{0.02\mathrm i}$ in three; before it at most 1.4 % and 3.7 % from hard disks and spheres; no exclusion 0.51 and 0.59 | 1 s, 1 min; 3 min |
| Fig. 3, the four conditions in the plane of trial exponents; gray: other numbers of droplets | [fig3_exponents.py](fig3_exponents.py), [plane.py](../../calculations/exponents/plane.py), `--check` for five points again, `--run` for all | modulus and phase of the pressure cross at $\Delta=1.5628$, $\beta=0.3281$, those of the amplitude at 1.5623, 0.3280 | 2 s, 1 s; 1 min; 30 min |
| Table I, exponents in $d$ dimensions | [direct.py](../../calculations/exponents/direct.py), the same with `2`, `2.25`, `2.5`, `2.75`, `3.25`, `3.5`; `--table` for the averages | $d=2$, 2.5, 3, 3.5: $\Delta=1.8752(18)$, 1.6537(71), 1.5627(46), 1.5163(15); $\nu=0.9999(6)$, 0.7548(6), 0.6301(8), 0.5515(11) | 1 min; 1 s |
| Barrier of a droplet from the same solution | [direct.py](../../calculations/exponents/direct.py) `--table` | $a=0.102(11)$, measured 0.1002(3) | 1 s |
| Known exponents and measured barrier, nothing adjusted | [direct.py](../../calculations/exponents/direct.py) `--table` | the four conditions hold within 5 %, on average over the orders | 1 s |
| ... errors | [errors.py](../../calculations/exponents/errors.py) | for $d\lt3.25$ the largest one is that of the calculated number of droplets | 1 s |
| ... inputs | [exponents/inputs.py](../../calculations/exponents/inputs.py), [dimensions/hard_spheres.py](../../calculations/dimensions/hard_spheres.py) | the list above | 1 min, 2 s |
| Other gases in two dimensions | [direct.py](../../calculations/exponents/direct.py) `2 --gas none --orders 12:14`, the same with `rods` and `spheres` | $\Delta=1.92$ without exclusion, 1.86 for rods, 1.88 for spheres, exact 1.875 | 1 min |
| Amplitude of the singularity alone, Eq. (20) | [direct.py](../../calculations/exponents/direct.py) `--table` | $\beta$ at the known $\Delta$ within 0.002 of the known value in seven dimensions | 1 s |
| Number of droplets to one, two, and three loops | [direct.py](../../calculations/exponents/direct.py) `--table`; again: `3 --loops 1`, `3 --loops 2` | $\Delta=1.555$, 1.559, 1.563 | 1 s; 1 min each |
| Droplets counted in the Ising model; barrier from the interface tension | [direct.py](../../calculations/exponents/direct.py) `--table`; again: `3 --count 2` | $\Delta=1.565(3)$; 1.5632(6) | 1 s; 1 min |
| Fig. 4, equation of state | [fig4_equation_of_state.py](fig4_equation_of_state.py), [comparison.py](../../calculations/equation_of_state/comparison.py) | largest deviation $6.0\times10^{-5}$; earlier forms 0.5, 1.2, 1.6 % | 5 s, 5 s |
| ... the simulation behind it | [make_table.py](../../calculations/simulation/analysis/make_table.py) | [table.json](../../data/simulation/table.json) | 9 min |
| Eq. (8), decay rate in a quantum magnet | [rate.py](../../calculations/droplets/decay/rate.py) | prefactor 0.17(2); at the barrier 10 the rate is a third of this law | 1 s |
| Eq. (12), the magnetization from the decay | [dispersion.py](../../calculations/equation_of_state/dispersion.py) | both sides agree to 11 digits, and $B$ is the finite part | 1 s |
| Eq. (13), barrier | [count/barrier.py](../../calculations/droplets/count/barrier.py) | $a=0.1002(3)$ from the interface tension, 0.1006(9) from the count | 1 s |
| Eq. (14), weight of a droplet at $w=13$ | [three_loop/weight.py](../../calculations/droplets/three_loop/weight.py); in the package: `droplet.ln_C(13)` | $C(13)=18.6$, 13.2, 10.4 to one, two, and three loops; $C(w)\simeq16\mathrm e^{-6/w}$ within 3 % for $w\ge10$ | 2 s |
| Solvable case, self-avoiding polygons | [polygons.py](../../calculations/yang_lee_edge/polygons.py) | identity of Airy functions, $\Delta=\frac32$ | 1 s |
| Eqs. (16) to (18), equation of state for given exponents | [solver](../../critical_droplets/solver/__init__.py), [solve.py](../../calculations/exponents/solve.py) | as many coefficients as conditions | |
| Eqs. (19), (20), (21), conditions at the edge | [direct.py](../../calculations/exponents/direct.py), [cluster_series.py](../../calculations/yang_lee_edge/cluster_series.py) | the four equations hold within 1 % at the best order | 1 min, 1 s |
| Table II, universal numbers | [ratios_3d.py](../../calculations/equation_of_state/ratios_3d.py); simulation: [make_table.py](../../calculations/simulation/analysis/make_table.py) | the table; an earlier simulation has $C^+/C^-=4.713(7)$, $A^+/A^-=0.536(2)$ | 15 s; 9 min |
| Eqs. (22) to (24), closed formula | [formula_fit.py](../../calculations/equation_of_state/formula_fit.py) | error $1.3\times10^{-5}$ in $M$, $1.1\times10^{-4}$ in $\chi$ | 5 s |
| ... and its continuation to complex field | [hard_sphere_test.py](../../calculations/equation_of_state/hard_sphere_test.py) | pressure $-0.222-0.006\mathrm i$ at the edge, hard spheres $-0.2198$ | 1 s |

`python reproduce.py --paper 1` runs these programs, except the simulation, and compares the results, in about 4 minutes. To use the equation of state, the decay rate, or the pressure of hard spheres in other work, see the [package](../../critical_droplets/README.md).

The picture on the front page is drawn by [guide.py](guide.py).
