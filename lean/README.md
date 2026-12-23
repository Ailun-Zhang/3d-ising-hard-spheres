# Formal proofs in Lean 4

The statements below are proved from [Mathlib](https://github.com/leanprover-community/mathlib4), without further axioms and without gaps. [THEOREMS.csv](THEOREMS.csv) lists the main theorems and the place of each statement in the [seven papers](../README.md#the-papers).

| File | What is proved | Paper |
|---|---|---|
| [Alexandrov.lean](CriticalDroplets/Alexandrov.lean) | Alexandrov's theorem on soap bubbles, in every dimension $d\ge2$: a bounded region with a smooth boundary at which surface tension and pressure balance consists of separate balls of one radius. | 1, 2 |
| [HardSpheres.lean](CriticalDroplets/HardSpheres.lean) | From these regions to the gas of hard spheres. Its pressure exists, is analytic up to the critical activity $Y_{\rm c}\lt0$, and is singular there. At the Yang–Lee edge $F_0-F=p_{\rm c}/(2R)^d$, under six physical premises (see below). | 1, 2 |
| [ContactDistance.lean](CriticalDroplets/ContactDistance.lean) | An interaction that acts only close to contact changes the gas through one length, the contact distance $d_{\rm c}$, up to the second order in its range. The bound depends on the number of particles. | 1, 2 |
| [EquationOfState.lean](CriticalDroplets/EquationOfState.lean) | The decay of the metastable state on any interval of fields determines the equation of state for given exponents, under the conditions (9) of paper 1. The last of them, (iv), is not needed here. | 1, 2 |
| [DecayExponents.lean](CriticalDroplets/DecayExponents.lean) | The decay at a single temperature determines the exponents $\beta$ and $\Delta$, under the conditions (9) of paper 1. | 1, 2 |
| [DecayEquationOfState.lean](CriticalDroplets/DecayEquationOfState.lean) | Both together, in the form printed in paper 1: under its conditions (9) the decay at a single temperature determines the exponents and the magnetization at all temperatures and fields. | 1, 2 |
| [MetastableDecay.lean](CriticalDroplets/MetastableDecay.lean) | The complex analysis behind these theorems, and examples showing that none of its assumptions can be dropped. | 1, 2 |
| [Accumulation.lean](CriticalDroplets/Accumulation.lean) | Let the law of a single droplet hold for large droplets, and let the free energy be bounded by a power of $1/\lvert h\rvert$ at small $\lvert h\rvert$. Then its singular points accumulate at zero field in the direction $\pi+\pi/[2(d-1)]$. If it is analytic up to the Yang–Lee edge, $\Delta\le\frac32+\frac{1}{2(d-1)}$. An explicit function attains this bound. | 2 |
| [SingularPointNearCritical.lean](CriticalDroplets/SingularPointNearCritical.lean) | If the pressure of the droplets is close to that of hard spheres on a segment that points to $Y=Y_{\rm c}$, it has a singular point nearby, or it becomes large there. The sharper inequality with points in a disk. | 2 |
| [DropletChain.lean](CriticalDroplets/DropletChain.lean) | Ising chain: the Yang–Lee edge is the critical point of the gas of droplets. | example |
| [LatticeTheorem.lean](CriticalDroplets/LatticeTheorem.lean) | Ising model in $d\ge2$ dimensions with clusters of at most $\ell^d$ sites: at low enough temperature it is a gas of hard cubes, without zeros as long as the weight of a cube stays below the critical activity by a fixed factor, and with a positive density of zeros close to the critical activity. | 4 |
| [BetheLattice.lean](CriticalDroplets/BetheLattice.lean) | Ising model on the Bethe lattice with $q\gt2$ neighbors: all high-field coefficients are positive at and below the critical temperature, and only there. | 5 |
| [BetheLattice2.lean](CriticalDroplets/BetheLattice2.lean) | The same model: the signs of all derivatives of the magnetization, the smallest zeros of the coefficients, and the Stieltjes property, which holds for the cavity variable and fails for the density. | 5 |
| [FluctuatingBodies.lean](CriticalDroplets/FluctuatingBodies.lean) | Hard bodies whose size and shape fluctuate, with complex weights that satisfy the conditions (C1) to (C4) of paper 6: they have the pressure of equal bodies below the critical activity, and zeros of the partition function near it. Abstract form, for any norm and any labels. | 6 |
| [DropletTheorem.lean](CriticalDroplets/DropletTheorem.lean) | Droplets with a surface and a volume energy, of sizes near the critical one or of all sizes: at large complex barriers they are a gas of equal bodies with the activity of the critical droplets. | 6 |
| [PressureContinuation.lean](CriticalDroplets/PressureContinuation.lean) | The pressure of droplets of all sizes, continued from negative fields through the positive ones to this gas. | 6 |
| [FluctuatingShape.lean](CriticalDroplets/FluctuatingShape.lean) | Boxes with independent sides, and ellipsoids: at large complex barriers they are a gas of equal cubes or balls, up to its critical point. The general theorem as printed, for bodies given as sets. | 6 |
| [LeeYangCubic.lean](CriticalDroplets/LeeYangCubic.lean) <br> [LeeYangWeights.lean](CriticalDroplets/LeeYangWeights.lean) | The theorem of Lee and Yang for cubic and quartic potentials with imaginary cubic coupling. On a finite set of sites with ferromagnetic couplings the partition function vanishes only for real values of the linear coupling, and the derivative of its logarithm at every single site has a definite sign. | 7 |
| [FreeEnergyLimit.lean](CriticalDroplets/FreeEnergyLimit.lean) <br> [SpectralDeterminant.lean](CriticalDroplets/SpectralDeterminant.lean) <br> [ZeroDensity.lean](CriticalDroplets/ZeroDensity.lean) <br> [DensityOfZeros.lean](CriticalDroplets/DensityOfZeros.lean) | From such partition functions to the free energy of a long or large system. It is analytic off the real axis, the density of the zeros determines it, and its cut begins where the zeros end. | 7 |
| [TraceSequences.lean](CriticalDroplets/TraceSequences.lean) <br> [CompactSpectrum.lean](CriticalDroplets/CompactSpectrum.lean) <br> [OscillatorRing.lean](CriticalDroplets/OscillatorRing.lean) <br> [HeatOperator.lean](CriticalDroplets/HeatOperator.lean) <br> [HilbertSchmidt.lean](CriticalDroplets/HilbertSchmidt.lean) <br> [HeatTrace.lean](CriticalDroplets/HeatTrace.lean) <br> [OscillatorOperator.lean](CriticalDroplets/OscillatorOperator.lean) <br> [OscillatorTrace.lean](CriticalDroplets/OscillatorTrace.lean) <br> [OscillatorTheorem.lean](CriticalDroplets/OscillatorTheorem.lean) <br> [OscillatorCorrelations.lean](CriticalDroplets/OscillatorCorrelations.lean) | One dimension, Theorem 2: the energy of the false vacuum is analytic at every coupling. It is a simple eigenvalue of the cubic oscillator, and all others have a larger real part. The integral over closed paths is the trace (3.9). The correlation functions of a long system, Eq. (3.7). | 7 |
| [TorusField.lean](CriticalDroplets/TorusField.lean) <br> [TorusFieldLimit.lean](CriticalDroplets/TorusFieldLimit.lean) <br> [TorusFieldConstants.lean](CriticalDroplets/TorusFieldConstants.lean) <br> [TorusFieldVariance.lean](CriticalDroplets/TorusFieldVariance.lean) <br> [TorusHalfPlane.lean](CriticalDroplets/TorusHalfPlane.lean) <br> [TorusUnits.lean](CriticalDroplets/TorusUnits.lean) | The $\varphi^3$ theory with imaginary coupling on a two-dimensional torus, as the limit of lattice theories. Its partition function has no zeros in a half-plane, for every coupling and every size. | 7 |
| [ClusterInduction.lean](CriticalDroplets/ClusterInduction.lean) <br> [FiniteRange.lean](CriticalDroplets/FiniteRange.lean) <br> [WickMoments.lean](CriticalDroplets/WickMoments.lean) <br> [ClusterField.lean](CriticalDroplets/ClusterField.lean) <br> [ClusterLattice.lean](CriticalDroplets/ClusterLattice.lean) <br> [ClusterLimit.lean](CriticalDroplets/ClusterLimit.lean) <br> [ClusterCopies.lean](CriticalDroplets/ClusterCopies.lean) <br> [ClusterSources.lean](CriticalDroplets/ClusterSources.lean) <br> [WeakCouplingTheorem.lean](CriticalDroplets/WeakCouplingTheorem.lean) | Proposition 4: the cluster expansion at weak coupling, with sources. | 7 |
| [FalseVacuumDirection.lean](CriticalDroplets/FalseVacuumDirection.lean) <br> [FalseVacuum.lean](CriticalDroplets/FalseVacuum.lean) <br> [FalseVacuumTorus.lean](CriticalDroplets/FalseVacuumTorus.lean) <br> [FalseVacuumCorrelations.lean](CriticalDroplets/FalseVacuumCorrelations.lean) <br> [TorusSources.lean](CriticalDroplets/TorusSources.lean) <br> [TorusCorrelations.lean](CriticalDroplets/TorusCorrelations.lean) <br> [TorusChi.lean](CriticalDroplets/TorusChi.lean) <br> [FalseVacuumDecay.lean](CriticalDroplets/FalseVacuumDecay.lean) <br> [TorusZeros.lean](CriticalDroplets/TorusZeros.lean) | Two dimensions, Theorem 3: the energy of the false vacuum is analytic at every coupling. Its cut is the limit of the zeros of the partition function on a large torus. The correlation functions exist in infinite volume and decay exponentially. | 7 |
| [FalseVacuumRate.lean](CriticalDroplets/FalseVacuumRate.lean) <br> [FalseVacuumFinal.lean](CriticalDroplets/FalseVacuumFinal.lean) | What follows for the plane of the coupling: one critical coupling, the relation between weak and strong coupling, and the coupling at which the decay rate is stationary. | 7 |
| [YangLeeEdge.lean](CriticalDroplets/YangLeeEdge.lean) <br> [YangLeeEdgeExample.lean](CriticalDroplets/YangLeeEdgeExample.lean) | The Ising class below the critical temperature: general facts fix the direction of the Yang–Lee edge (Theorem 5), but not that no singularity comes before it (Theorem 6). | 7 |

The theorems of papers 4, 5, and 6 and `Alexandrov.lean` start from the definitions of the objects and assume nothing else. So do the theorems of paper 7, except Theorem 5, which starts from the facts (i) to (iii) of the text. The Ising model of `LatticeTheorem.lean` is defined by its spins, and the field theory of paper 7 by its functional integral.

The formal proofs take the same steps as the printed ones.

## The premises of the physical theorem

`HardSpheres.critical_point_of_droplets` states that the Yang–Lee edge is the first field at which the droplets have the critical activity of hard spheres, and that $F_0-F=p_{\rm c}/(2R)^d$ there. Everything about hard spheres and about the regions is proved. The following statements about the magnet are premises:

1. **Two routes.** The partition functions with and without droplets differ by the regions of the stable phase at which the weight is stationary. Each region enters with this weight and one factor per droplet. This premise carries the physics. It is the method of steepest descent without corrections.
2. **Analytic input.** The free energy without droplets, the radius, the barrier, and the factor of a droplet are analytic along the route, which starts where droplets are rare.
3. **The route stays inside.** Until the activity $Y$ reaches $Y_{\rm c}$ for the first time, $|Y|\lt|Y_{\rm c}|$.
4. **The activity passes through $Y_{\rm c}$.** Its derivative with respect to the field is not zero there.
5. **Nothing happens before the edge.** The free energy has no singularity before the edge. This is the extended analyticity of Fonseca and Zamolodchikov.
6. **The edge is a singularity** of the free energy.

`HardSpheres.critical_point_contact` contains the same statement for droplets with a contact distance $d_{\rm c}$ in the place of $2R$. There the gas law $F=F_0-p(Y)/d_{\rm c}^d$ takes the place of the first premise. The premises can be met together, and counterexamples show that neither the gas law nor any of the premises 3 to 6 can be dropped.

## Check the proofs

With [Elan](https://github.com/leanprover/elan) installed, run in this folder

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

or `python lean/verify.py` from the root of the repository, which also checks the axioms and the list of theorems. The project pins Lean 4.36.0 and one [revision of Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The complete build takes about 30 minutes on two cores and up to 5 GB of memory per file. Lake compiles as many files at the same time as the processor has threads. If the memory is not sufficient for this, set the environment variable `LEAN_NUM_THREADS`, for example to 2.

For one file only, replace `lake build` by `lake build CriticalDroplets.BetheLattice`, with the name of the file in the table above. This one takes less than a minute.

`python lean/verify.py --direct` compiles the files without Lake if a compiled Mathlib of this revision is at hand. The environment variable `LEAN_OPTIONS`, for example `-j 2 -M 8192`, limits the number of threads and the memory in MB.

## Printed statements without a formal proof

All numbered theorems, propositions, corollaries, and lemmas of the papers are proved. Not formalized are the numerical results and:

* The dispersion relation, Eq. (12) of paper 1 and Eq. (17) of paper 2.
* Paper 2: the numbers in Eq. (73), the linear program behind them, the counterexample (F7), and the polygons of Sec. IV H.
* Paper 5: the orders $N$ in Eq. (4.7), Remark 5, and the relations of Sec. 5.2.
* Paper 6: the two remarks after Lemma 11, on degenerate saddle points and on cubes with a fixed window, and the rods of Sec. 6.
* Paper 7: the cubic theory as a limit of Ising spins in Sec. 2, the excited levels in Sec. 3.3, the semiclassical rate (5.2), Sec. 6 apart from Eq. (6.1), and Sec. 7.2 apart from Theorem 6.

## What stays outside

* The six premises above for the Ising class, in particular the corrections to the first one at a finite barrier. Paper 1 derives the gas of hard spheres for large droplets and tests it at the edge, where the radius of a droplet is 5.5 correlation lengths.
* The conditions (9) of paper 1 for the Ising class, which the theorems on the decay assume.
* The facts (i) to (iii) of paper 7, Sec. 7, on the Ising class, from which Theorem 5 starts.
* The law of one droplet near the metastable direction, the input of `Accumulation.lean`.
* `ContactDistance.lean` treats every finite order in the activity. The bound is not uniform in the number of droplets.
* On the chain, the derivation of the droplet equation from a finite ring. The file starts from the equation of the gas. At the edge the sum over the droplet sizes diverges, and the statement is about the summed equation.
* On the Bethe lattice, the physical meaning of the tree recursion and of $u_c$ as the critical point.
