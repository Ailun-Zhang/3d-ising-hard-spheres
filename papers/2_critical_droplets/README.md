# Critical droplets as hard spheres: Exponents and equation of state of the Ising universality class

Alan Zhang, 2026 · [PDF](Zhang_critical_droplets_as_hard_spheres.pdf) (CC BY 4.0) · [doi:10.5281/zenodo.25534725](https://doi.org/10.5281/zenodo.25534725) · [all papers](../../README.md#the-papers)

*The full account of [paper 1](../1_ising_from_hard_spheres/README.md).*

The gas of critical droplets is derived, tested in one, two, and three dimensions, and used to calculate the critical exponents. With the known exponents it gives the equation of state of the Ising class for all temperatures and fields near the critical point.

```bibtex
@misc{Zhang2026CriticalDroplets,
  author = {Zhang, Alan},
  title  = {Critical droplets as hard spheres: {Exponents} and equation of state of the {Ising} universality class},
  year   = {2026},
  doi    = {10.5281/zenodo.25534725}
}
```

## Start here

In the root of the repository:

```sh
pip install -r requirements.txt
python calculations/yang_lee_edge/two_dimensions.py
```

```text
 n    field theory w (relative error)      hard disks             fluctuating walls      |w_gas/w - 1| in per cent
 1     2.3377  +5.6438 i  (0.0004)       1.8758  +5.9794 i     2.3225  +5.6419 i     0.25   (hard disks 9.37)
 2     2.8610 +12.0901 i  (0.0003)       2.5760 +12.3609 i     2.8640 +12.0953 i     0.05   (hard disks 3.16)
 3     3.1711 +18.4546 i  (0.0009)       2.9809 +18.6914 i     3.1995 +18.4671 i     0.17   (hard disks 1.62)
```

In two dimensions everything is known. The program compares the fields at which the Ising field theory is singular, given by the barrier $w$ of a droplet, with the fields at which the gas of droplets is critical. The first line is the Yang–Lee edge. Six points agree within 0.3 %.

## From the paper to the proofs

| In the paper | Lean theorem |
|---|---|
| Theorem 1, Corollary 1: under the conditions (9) of paper 1 the decay determines the function; (iv) is not needed | `EquationOfState.no_decay_no_magnetization`, `EquationOfState.same_exponents_same_state` |
| Theorem 2: under the conditions (9) of paper 1 it determines the exponents and the function | `EquationOfState.decay_determines_equation_of_state` |
| Theorem 3, Corollary 2: singular points accumulate, bound on $\Delta$, from the law of one droplet and a power bound | `Accumulation.no_bounded_continuation`, `Accumulation.singular_points_in_field`, `Accumulation.gap_exponent_le` |
| App. F, Eq. (F2): this bound cannot be improved | `Accumulation.gap_exponent_optimal`, `Accumulation.sizeGas_attains` |
| Theorem 4, Eq. (F6): a singular point near the first solution of $Y=Y_{\rm c}$ | `SingularPoint.singular_point_near_first_solution`, `SingularPoint.linear_program_bound` |
| Sec. IV A: bounded stationary regions with a smooth boundary are unions of equal balls | `Alexandrov.stationary_regions` |
| Sec. IV B: one contact distance, to first order in the range of the interaction | `ContactDistance.cluster_near_contact`, `ContactDistance.gas_law_near_contact` |
| Sec. IV E: pressure of hard spheres, Eq. (1) from six premises | `HardSpheres.hard_sphere_pressure`, `HardSpheres.critical_point_of_droplets` |

The files, the premises, and the way to check them: [lean/README.md](../../lean/README.md).

## From the paper to the programs

Run all commands from the root of the repository. The figure programs are in this folder and write to `build/papers/2_critical_droplets/`. All others are in [calculations](../../calculations/). They reproduce the printed exponents within one unit of the last digit, and their errors within two.

| In the paper | Program | Value to expect | Time |
|---|---|---|---|
| **II. Equation of state** | | | |
| Fig. 1, planes of $z$ and $\theta$ | [fig1_planes.py](fig1_planes.py) | drawing | 1 s |
| Sec. II A, twelve coefficients in two dimensions | [twelve_coefficients.py](../../calculations/equation_of_state/twelve_coefficients.py) | closest singular points at $\lvert z\rvert=2.42$ and $48.2^\circ$ | 1 s |
| Eq. (17), sum rule | [function_2d.py](../../calculations/equation_of_state/function_2d.py) | $B=1.3578383$ in two dimensions | 15 s |
| Sec. II C, solved cases | [solved_cases.py](../../calculations/equation_of_state/solved_cases.py) | five identities | 2 s |
| **III. One droplet** | | | |
| Eqs. (40), (38), barrier | [count/barrier.py](../../calculations/droplets/count/barrier.py), [function_2d.py](../../calculations/equation_of_state/function_2d.py) | $a=0.1006(9)$, from the tension 0.1002(3); two dimensions 0.08341 | 1 s, 15 s |
| Fig. 7, graphs of one, two, and three loops | [fig7_diagrams.py](fig7_diagrams.py) | all graphs are generated and compared with the drawing: 3 and 12 | 1 s |
| Eqs. (44), (D2), (D4), constant $C$ | [two_loop/weight.py](../../calculations/droplets/two_loop/weight.py), `--run 3` for all droplets | $X_2$: constant 0.8033; $-0.01409/s$; $C=17.0$. One dimension: $-169/64$, $-71/48$. Two dimensions: no constant | 15 s; 5 min |
| Eq. (D3), one loop | [one_loop/constant.py](../../calculations/droplets/one_loop/constant.py), [determinant.py](../../calculations/droplets/one_loop/determinant.py) `10 20` | $-5.941$ | 1 s; 15 s |
| Eq. (D8), tension of a flat wall | [two_loop/flat_wall.py](../../calculations/droplets/two_loop/flat_wall.py) | 1.8118 | 5 min |
| Eqs. (D5) to (D7), graphs of three loops | [three_loop/graphs.py](../../calculations/droplets/three_loop/graphs.py), [tetrahedron.py](../../calculations/droplets/three_loop/tetrahedron.py); one droplet again: [three_loop/weight.py](../../calculations/droplets/three_loop/weight.py) `--run 4` | equal to the stored graphs | 9 min |
| ... tests in one and two dimensions | [one_dimension.py](../../calculations/droplets/three_loop/one_dimension.py), [wall_on_circle.py](../../calculations/droplets/three_loop/wall_on_circle.py), the same with `8` for one length | $-18267/2048$ and $-315/128$ to nine digits; constant $-0.05770$, exact $-0.05769$ | 6 s, 1 s; 30 s |
| ... other conditions on the translations | [translations.py](../../calculations/droplets/three_loop/translations.py) | single graphs change by 0.7, $X_3$ by less than $3\times10^{-5}$ | 1 s; `--run 2 wide` 6 min |
| Eqs. (D8), (D9), third order | [homogeneous_phase.py](../../calculations/droplets/three_loop/homogeneous_phase.py), [wall_on_sphere.py](../../calculations/droplets/three_loop/wall_on_sphere.py), the same with `4` for one wall | $M_0$: $-0.8871$, $\xi^{-2}$: $-2.2846$, tension $-2.460(1)$; $s u_{\rm R}/2=1-0.2003\bar u+0.0028\bar u^2-0.0070\bar u^3$ | 1 s, 1 s; 2 min |
| Eqs. (D10), (D12), Table VII, weight to three loops | [three_loop/weight.py](../../calculations/droplets/three_loop/weight.py), [conversion.py](../../calculations/droplets/three_loop/conversion.py); in the package: `droplet.ln_C(w)` | $C(13)=10.4(1.8)$ from $4.28-1.35-0.34-0.24$; tension from the droplets alone $-2.460(6)$ | 2 s |
| ... droplets at complex field | [three_loop/weight.py](../../calculations/droplets/three_loop/weight.py); a droplet again: `--complex 13.5 0.2`; one graph of it for one momentum: `--momentum 1.8` | $T_3=-0.373(4)+0.067(8)\mathrm i$ at $w=13.5\mathrm e^{0.2\mathrm i}$, from the real droplets $-0.369+0.070\mathrm i$; $-0.339(4)+0.110(13)\mathrm i$ at the phase 0.37 and $-0.332(4)+0.144(14)\mathrm i$ at 0.45, from the real droplets $-0.327+0.105\mathrm i$ and $-0.304+0.131\mathrm i$; with the lower momenta of the paper the last two agree within 0.03 in the real and 0.06 in the imaginary part | 2 s; 45 min; 4 min |
| Eqs. (45), (D13), logarithm | [two_loop/logarithm.py](../../calculations/droplets/two_loop/logarithm.py) | $-\frac13$ with two regularizations | 15 s |
| Eq. (D11), Table VII, finite droplets to two loops | [two_loop/finite_size.py](../../calculations/droplets/two_loop/finite_size.py), `--run` for all points | $C(w)=13.2$, 13.8, 14.3, 14.7 at $w=13$, 16, 20, 25; coefficient of $1/w$: $-2.3(1)$ | 6 s; 15 min |
| Fig. 2, Eq. (48), App. C, droplets counted at zero field, and one, two, and three loops | [fig2_density.py](fig2_density.py), [count/fit.py](../../calculations/droplets/count/fit.py) | $C=14.9(1.9)$; two dimensions, counted/exact 1.000(5) | 5 s, 1 s |
| App. C, runs at zero field | [count/density.py](../../calculations/droplets/count/density.py) `3` | equal to the [stored points](../../data/droplet_count/points.json) | 3 min |
| **IV. Gas of droplets** | | | |
| Eqs. (58), (E2), second order | [hard_sphere_response.py](../../calculations/droplets/contact/hard_sphere_response.py), the same with `3` | $C_v=2.080$; $P_v=0.79$ and 0.98 for $d=2$, 3 | 20 s, 30 s |
| Eqs. (61), (62), contact in two dimensions | [walls_2d/contact_distance.py](../../calculations/droplets/walls_2d/contact_distance.py) | 1.2551; 0.6276, $-0.0266$, $-0.1277$ | 20 s |
| Eqs. (65), (E7), (E8), contact in three dimensions | [contact/excluded_volume.py](../../calculations/droplets/contact/excluded_volume.py) | $(d_{\rm c}/2R)^3$ at the edge, where the formula is not controlled: $2.18\mathrm e^{-0.86\mathrm i}$ with the constants measured in the Ising model, $2.19\mathrm e^{-0.76\mathrm i}$ with those of field theory | 1 min |
| App. E 2, attraction measured in the metastable phase | [contact/measured_attraction.py](../../calculations/droplets/contact/measured_attraction.py) | contact volume at $\lvert w\rvert=20$ and 25: 0.9 to 1.05 times the calculated one, phase lower by 0.1 to 0.3 | 40 s |
| Sec. IV D, exclusion and decay | [three_dimensions.py](../../calculations/yang_lee_edge/three_dimensions.py) | single droplets/all droplets 1.57 at $w=10$, 1.01 at 16 | 15 s |
| Table II, Eq. (68), hard spheres | [cluster_series.py](../../calculations/yang_lee_edge/cluster_series.py), [hard_spheres.py](../../calculations/yang_lee_edge/hard_spheres.py) | $d=2$: $-0.19457(2)$, $-0.3803(2)$, $1.63(2)$; $d=3$: $-0.12879(2)$, $-0.2198(1)$, $-2.48(4)$; $d=4$: $-0.10004(4)$, $-0.1588(2)$, $-0.76(3)$ | 1 s, 1 s |
| Eq. (71), Table III, condition $Y=Y_{\rm c}$ alone | [one_line.py](../../one_line.py) `--more` | large droplets 1.903 and 1.575; with the weight of finite droplets 1.906 and 1.580; with their contact distance 1.874 and, with measured constants, 1.563, with those of field theory 1.564 | 1 s |
| ... contact distance of Eq. (62); other weights for $d=3$ | [two_dimensions.py](../../calculations/yang_lee_edge/two_dimensions.py), [three_dimensions.py](../../calculations/yang_lee_edge/three_dimensions.py) | 1.876; 1.559, 1.562, 1.564 for one, two, and three loops, 1.566 for the counted number | 2 s, 15 s |
| Eq. (73), Theorem 4 | [bounds.py](../../calculations/yang_lee_edge/bounds.py) | $1.838\le\Delta\le1.914$ for $d=2$, $\Delta\le1.60$ for $d=3$, with $10\lvert p_{\rm c}\rvert$ 1.65 | 2 min; `--coarse` 20 s |
| Eqs. (80) to (84), self-avoiding polygons | [polygons.py](../../calculations/yang_lee_edge/polygons.py) | $w_n=4.77\mathrm i$, $11.02\mathrm i$, $17.29\mathrm i$; $\Delta=\frac32$ | 1 s |
| Sec. IV H, other loop gases | [loop_gases.py](../../calculations/yang_lee_edge/loop_gases.py) | 1.89 and 1.86 for $n_{\rm w}=0.7$ and 1.3; agreement at 1.001 | 1 s |
| Eqs. (85) to (87), Table IV for $d=1$ | [cubic_oscillator.py](../../calculations/yang_lee_edge/cubic_oscillator.py) | $\lvert w\rvert=6.99$, $0.975\mathrm e^{0.011\mathrm i}$; first ratio $0.99\mathrm e^{-0.01\mathrm i}$, second 0.99 | 1 s |
| **V. Two dimensions** | | | |
| Fig. 3(a), levels on a circle | [fig3_circle.py](fig3_circle.py), [levels.py](../../calculations/yang_lee_edge/field_theory_2d/levels.py) | gas and field theory differ by at most $0.04\times2\pi/L$ | 1 s, 2 min |
| Fig. 3(b), Eq. (90), contact distance | [circle.py](../../calculations/yang_lee_edge/field_theory_2d/circle.py) `--table` | measured/calculated at six fields $1.000(3)\mathrm e^{0.007(2)\mathrm i}$ | 5 min |
| Eqs. (91), (92), Table IV for $d=2$ | [edge_pressure.py](../../calculations/yang_lee_edge/edge_pressure.py), [circle.py](../../calculations/yang_lee_edge/field_theory_2d/circle.py) | $0.2304\mathrm e^{-2.834\mathrm i}$; $\lvert F_0-F\rvert/\lvert z_1\rvert=2.02$, disks 2.02; $\lvert\mathcal G\rvert=0.936$; $d_{\rm c}/2R=1.315(2)\mathrm e^{-0.201(1)\mathrm i}$ | 1 min, 20 s |
| Table IV for $d=3$ | [three_dimensions.py](../../calculations/yang_lee_edge/three_dimensions.py), [edge_pressure.py](../../calculations/yang_lee_edge/edge_pressure.py) | first ratio 1.11 with the phase 0.00, 0.11, 0.04, or 0.19 for the variation of the counted droplets, of two loops, of three loops, and for none; second ratio $0.98\mathrm e^{0.03\mathrm i}$ | 15 s, 1 min |
| Eqs. (93), (103), pressure against activity, nothing adjusted | [pressure_curve.py](../../calculations/yang_lee_edge/pressure_curve.py), `--all` for all orders; $d=3$: contact distance with the constants measured in magnets | at the edge $Y/Y_{\rm c}=1.012\mathrm e^{-0.062\mathrm i}$, $p/p_{\rm c}=1.045\mathrm e^{-0.112\mathrm i}$ in two dimensions, $1.00\mathrm e^{-0.02\mathrm i}$ and $1.04\mathrm e^{0.02\mathrm i}$ in three | 1 min; 3 min |
| Fig. 4, Eq. (95), six critical points | [fig4_points.py](fig4_points.py), [two_dimensions.py](../../calculations/yang_lee_edge/two_dimensions.py); a point again: [critical_points.py](../../calculations/yang_lee_edge/field_theory_2d/critical_points.py) `20 "2:-70:12.6,14"` | the table above | 2 s, 2 s; 40 s |
| **VI. Critical exponents** | | weight of a droplet: exact for $d=2$, three loops for $d=3$, two loops in the other dimensions | |
| Table V, Eq. (98) | [direct.py](../../calculations/exponents/direct.py) `3`, the same with 2, 2.25, 2.5, 2.75, 3.25, 3.5; all orders: `3 --orders 14:26`; averages: `--table` | $d=3$: $\Delta=1.5627(46)$, $\beta=0.3277(68)$, $\nu=0.6301(8)$; $\chi^2=17$ for the fourteen exponents of seven dimensions | 1 min; 5 min; 1 s |
| ... errors | [errors.py](../../calculations/exponents/errors.py); again: `3` | $d=3$: number of droplets 0.0038, its phase 0.0010, higher orders of the gas 0.0022, tension 0.0008 in $\Delta$ | 1 s; 1 min |
| ... test in two dimensions, App. A | [exact_exponents.py](../../calculations/exponents/exact_exponents.py) | exact exponents and barrier put in: $F_0-F$ 2 to 3.5 % too small, $\lvert\mathcal G\rvert$ 5 to 8 % too large | 10 s |
| ... inputs | [exponents/inputs.py](../../calculations/exponents/inputs.py), [dimensions/hard_spheres.py](../../calculations/dimensions/hard_spheres.py) | constants of hard spheres in $d$ dimensions, weight of a droplet | 1 min, 2 s |
| Sec. VI B, search for a second solution | [scan.py](../../calculations/exponents/scan.py); again: `--run 3` | one valley for $d=2$, 2.5, and 3 (two loops) | 1 s; 1 h |
| Sec. VI C, strength of the singularity alone, and number of droplets left open | [direct.py](../../calculations/exponents/direct.py) `--table`; one point of the curve: `3 --shift -0.4` | $\beta$ at the known $\Delta$ within 0.002 of the known value in seven dimensions | 1 s; 1 min |
| Fig. 5 | [fig5_curves.py](fig5_curves.py) | solutions in the plane of the exponents | 2 s |
| Table V, strength; Eq. (102), third relation; stiffness | [direct.py](../../calculations/exponents/direct.py) `--table` | strength 0.67, 0.73(4), 0.86(12), 0.91(13), 0.93(17), 0.94(9), 1.06(7) | 1 s |
| Eq. (101), contact volume at the edge for the known exponents | [pressure_curve.py](../../calculations/yang_lee_edge/pressure_curve.py) | $2.11\mathrm e^{-0.88\mathrm i}$ | 1 min |
| Eq. (100) and the strength of the singularity, App. A | [edge_pressure.py](../../calculations/yang_lee_edge/edge_pressure.py) | $(2R)^3(F-F_0)=0.105(3)\mathrm e^{0.87\mathrm i}$, $\lvert\mathcal G\rvert=1.30(3)$, mean of orders 18 to 22 | 1 min |
| Eq. (99), information on the droplets | [direct.py](../../calculations/exponents/direct.py) `--table`; again: `3 --loops 1`, `3 --loops 2`, `3 --count 2` | $\Delta=1.555$, 1.559, 1.563 for one, two, and three loops; counted 1.565(3); measured barrier 1.5632(6) | 1 s; 1 min each |
| Table VI, other gases | [direct.py](../../calculations/exponents/direct.py) `--table`; again: `2 --gas none --orders 12:14`, the same with `rods`, `spheres` | the table; at the edge $Y/Y_{\rm c}=0.98\mathrm e^{-0.03\mathrm i}$ for disks | 1 s; 1 min |
| ... in three dimensions | [direct.py](../../calculations/exponents/direct.py) `--table`; again: `3 --gas none`, `3 --gas none --shift 0.4` | no exclusion $\Delta=1.570$; with the measured barrier the required number of droplets is 0.95(16) times the calculated one for hard spheres, 1.75(17) times without exclusion | 1 s; 1 min each |
| Sec. VI E, dimension and number of droplets | [direct.py](../../calculations/exponents/direct.py) `--table` | half the number changes $\Delta$ by 0.046, 0.008, 0.0006 for $d=2$, 3, 3.5; barrier at the edge $\lvert w\rvert=13$, 20, 33 for $d=3$, 3.25, 3.5 | 1 s |
| ... sharp contact, $2\lt d\lt4$ | [dimensions/gap_exponent.py](../../calculations/dimensions/gap_exponent.py) | $\arg w/\pi$ within 0.03 of the known value for sharp contact | 1 s; `--all` 2 min |
| ... below two dimensions | [below_two.py](../../calculations/dimensions/below_two.py) | $d=1.80$ and 1.71 | 1 s |
| **VII. Three dimensions** | | | |
| Eq. (104), one function for all activities | [one_function.py](../../calculations/yang_lee_edge/one_function.py) | $Y/Y_{\rm c}=1.002\mathrm e^{0.006\mathrm i}$, $p/p_{\rm c}=1.011\mathrm e^{-0.019\mathrm i}$; deviation from the gas law 0.3 % for $\lvert Y\rvert\lt0.05\lvert Y_{\rm c}\rvert$, 0.9 % up to the critical point | 1 min |
| Eq. (105), counted droplets | [three_dimensions.py](../../calculations/yang_lee_edge/three_dimensions.py) | $C=15.5(1.2)$, $c_1=-5.9(1.0)$, $C(13)=9.2$; with their number the first ratio is 1.17 | 15 s |
| Table VIII, universal numbers | [ratios_3d.py](../../calculations/equation_of_state/ratios_3d.py); simulation: [make_table.py](../../calculations/simulation/analysis/make_table.py) | 14 numbers | 20 s; 9 min |
| Scaling function against the simulation | [comparison.py](../../calculations/equation_of_state/comparison.py) | $6.0\times10^{-5}$; earlier forms 0.5 to 1.6 % | 5 s |
| Metastable magnetization | [metastable.py](../../calculations/equation_of_state/metastable.py) | $\mathrm{Im}\ M=0.037M_0$ at $y=0.10$; edge at $\lvert y\rvert=0.0874$ | 7 s |
| Fig. 6, Table VII, decay | [fig6_decay.py](fig6_decay.py), [imaginary_part.py](../../calculations/droplets/decay/imaginary_part.py) | $\mathcal A=5.24(10)$, 7.74(24), 8.8(4), 10.0(7), 10.8(13) at $w=10$, 12, 13, 14.5, 16; measured/calculated 1.00(10) | 30 s |
| App. C, metastable Ising model | [count/small.py](../../calculations/droplets/count/small.py) | $\mathcal A$ in 14 sets of runs | 10 s |
| Sec. VII D, path of the edge | [finite_size_law.py](../../calculations/complex_temperature/finite_size_law.py); positions: [exceptional_points.py](../../calculations/complex_temperature/exceptional_points.py) `sphere 11 24` | at $\arg t=150^\circ$: modulus 0.988, phase $-1.6^\circ$ | 10 s; 30 s |
| ... next critical point | [three_dimensions.py](../../calculations/yang_lee_edge/three_dimensions.py) | $22^\circ$, ratio of the fields 0.85 | 15 s |
| ... first zeros in an imaginary field | [zeros.py](../../calculations/equation_of_state/zeros.py) | measured/predicted within 1 % | 6 s |
| **VIII. Applications** | | | |
| Eqs. (108), (109), closed formula | [formula_fit.py](../../calculations/equation_of_state/formula_fit.py); to use it: [critical_droplets](../../critical_droplets/README.md) | $1.3\times10^{-5}$ in $M$, $1.1\times10^{-4}$ in $\chi$ | 5 s |
| Maximum of the susceptibility | [metastable.py](../../calculations/equation_of_state/metastable.py) | 1.7388 | 7 s |
| ... sign of the fourth cumulant | [cumulants.py](../../calculations/equation_of_state/cumulants.py) | negative for $t\gt0$ and $\lvert h\rvert/t^\Delta\lt0.1595$ | 7 s |
| Eqs. (111), (112), decay rate | [rate.py](../../calculations/droplets/decay/rate.py) | 0.17(2); $\mathcal A/C=0.35$, 0.52, 0.59, 0.72 | 1 s |
| Sec. VIII B, quantum Ising model on the square lattice | [amplitudes.py](../../calculations/droplets/quantum_lattice/amplitudes.py) | lifetime 6 for $g=2.6$, $h=0.089$ | 2 s |
| **Appendices** | | | |
| Eq. (A6), dependence on the order | [edge_pressure.py](../../calculations/yang_lee_edge/edge_pressure.py) `--table` | $C^+/C^-=4.7140$, 4.7129, 4.7127, 4.7127 for $J=18$ to 24 | 2 min |
| App. B, finite size | [finite_size.py](../../calculations/simulation/analysis/finite_size.py), more in [simulation](../../calculations/simulation/README.md) | exact one-particle formula against the lattices | 1 min |
| ... free scaling dimensions, energy, calculated function inserted | [tests.py](../../calculations/simulation/analysis/tests.py) | $\chi^2=1234.6$ for 1189; $\Delta_\sigma=0.5182(2)$, $\Delta_\epsilon=1.4127(1)$; $\chi^2$ higher by 7.5 for eight degrees of freedom, by 5.7 for the magnetization alone | 1 min |
| Eq. (E6), attraction of two walls | [walls/attraction.py](../../calculations/droplets/walls/attraction.py) | $K_0=0.64$, power $2\omega_{\rm w}-0.012(26)$ | 1 s |

`python reproduce.py --paper 2` runs most of these programs and compares the results, in about 9 minutes. `--full` adds the long ones.

## Programs in C

Five programs produced stored data. They need GCC and a processor with AVX2; the header of each file documents its arguments and its output. [cluster_series.c](../../calculations/yang_lee_edge/cluster_series.c) is the sixth and runs everywhere.

| Program | What it does |
|---|---|
| [bcmc.c](../../calculations/simulation/bcmc.c) | Blume–Capel and Ising models in a field (Linux), 3900 thread hours |
| [drop.c](../../calculations/droplets/count/drop.c) | umbrella sampling in the magnetization at zero field |
| [small.c](../../calculations/droplets/count/small.c) | flat histogram in the size of one droplet in a reversed field |
| [wall.c](../../calculations/droplets/walls/wall.c) | slab with two walls and pure phase |
| [tfim.c](../../calculations/droplets/quantum_lattice/tfim.c) | quantum Ising model in continuous imaginary time |

```sh
mkdir -p build
gcc -std=gnu99 -O3 -mavx2 -mbmi2 -mfma -funroll-loops calculations/droplets/count/small.c -o build/small -lm
python calculations/droplets/count/small.py --input E 0.236025      # writes an input file and prints the command of a test run
gcc -std=gnu99 -O3 -ffast-math calculations/yang_lee_edge/cluster_series.c -o build/cluster_series -lm
python calculations/yang_lee_edge/cluster_series.py --run 2 60      # new coefficients for hard disks against the stored ones, 1 min
```
