# critical_droplets

```sh
pip install git+https://github.com/Ailun-Zhang/3d-ising-hard-spheres
```

Four things from the [papers](../README.md#the-papers), as Python functions. They need only NumPy, take numbers or arrays, and state their units, range, and error in their docstrings. Each file also works alone: copy it into your project.

| Function | What it gives | File |
|---|---|---|
| `magnetization(t, h)`, `susceptibility(t, h)` | equation of state of the three-dimensional Ising class | [equation_of_state.py](equation_of_state.py) |
| `decay_rate(h, M0, chi)` | decay rate of the metastable state of a two-dimensional quantum magnet | [droplet.py](droplet.py) |
| `droplet.barrier`, `droplet.ln_C`, `droplet.number` | barrier, weight in field theory to three loops, and number of critical droplets | [droplet.py](droplet.py) |
| `hard_spheres.pressure(Y, d=3)`, `hard_spheres.Yc`, `.pc`, `.Ap` | hard spheres and hard disks at negative activity | [hard_spheres.py](hard_spheres.py) |

## Equation of state

Uniaxial magnets, fluids, binary mixtures, and the critical point of quantum chromodynamics, if it exists, share one function $M(t,h)$ near their critical point. Here it is in the units

$$M=(-t)^{\beta}\ \text{ for } t\lt0,\ h\to0^+,\qquad M=h^{1/\delta}\ \text{ for } t=0 .$$

```python
from critical_droplets import magnetization, susceptibility

magnetization(t=-0.5, h=0.02)                 # 0.813085   error 1e-5
susceptibility(t=-0.5, h=0.02)                # 0.735688   error 1e-4
```

### With your own data

Your system brings two constants. Any units of $t$, $h$, and $M$ will do, as long as $t$ is proportional to $T-T_{\rm c}$.

1. Fit the spontaneous magnetization below $T_{\rm c}$ to $M=B(-t)^\beta$ with $\beta=0.32642$. This gives $B$.
2. Fit the magnetization at $T_{\rm c}$ to $h=DM^\delta$ with $\delta=4.7898$. This gives $D$.
3. At every other temperature and field $M=$ `magnetization(B**(1/BETA)*t, h/D)` and $\partial M/\partial h=$ `susceptibility(B**(1/BETA)*t, h/D)/D`.

For a fluid $M$ is the density minus the critical density, $h$ the chemical potential minus its value at coexistence, and step 1 the width of the coexistence curve.

An example from a [simulation](../calculations/simulation/README.md): the Blume–Capel model, a lattice magnet with spins $0$ and $\pm1$, where $t=\beta_{\rm c}-\beta$ is the distance of the inverse temperature from its critical value. One measurement below $T_{\rm c}$ and one at $T_{\rm c}$ fix both constants.

```python
from critical_droplets import BETA, DELTA, magnetization, susceptibility

B = 0.199169/0.000873**BETA                                       # M = 0.199169 at t = -0.000873, h -> 0+     B = 1.985
D = 1.8492e-4/0.171752**DELTA                                     # M = 0.171752 at t = 0, h = 1.8492e-4       D = 0.8544

magnetization(B**(1/BETA)*0.001309, 3.1336e-4/D)                  # 0.1170     measured 0.11687(2)
susceptibility(B**(1/BETA)*0.001309, 3.1336e-4/D)/D               # 219.4      measured 219.3(4)
```

The formula with these two constants reproduces the magnetization at 33 other temperatures and fields within 0.4 % and the susceptibility within 1.1 % ([metric_factors.py](../calculations/equation_of_state/metric_factors.py)). The difference is not an error of the formula. It comes from corrections to scaling and shrinks as the critical point is approached.

## Decay of a metastable state

A two-dimensional quantum magnet close to its critical point, whose field has been reversed, decays through bubbles of the stable phase. The rate per area and time follows from two static quantities.

```python
from critical_droplets import decay_rate

decay_rate(h=0.08, M0=1, chi=1)               # 6.9e-06   error 10 %
```

`M0` is the magnetization per area and `chi` the static susceptibility $\partial M/\partial h$ per area, both for $h\to0^+$. The field `h` couples to the magnetization as $-hM$. The result has the unit of $M_0^2/\chi$, an energy per area; with $\hbar=1$ this is a rate per area. The formula holds for $\chi h/M_0\lt0.1$ if the correlation length is much larger than the lattice spacing.

The weight of a single droplet with the barrier $w$ is $\mathrm iC(w)w^{8/3}\mathrm e^{-w}$ in the volume $(2R)^3$ of the droplet. Field theory gives $C(w)$ to one, two, or three loops:

```python
from critical_droplets import droplet

droplet.ln_C(13)                              # 2.342    C = 10.4, error 17 %; 9 < w < 40, real or complex
droplet.ln_C(13, loops=2)                     # 2.584
```

## Hard spheres at negative activity

```python
from critical_droplets import hard_spheres

hard_spheres.pressure(-0.10)                  # -0.13544   error 1e-4
hard_spheres.Yc[3]                            # (-0.12879, 2e-05): critical activity of hard spheres and its error
hard_spheres.pressure(-0.15, d=2)             # hard disks
```

The spheres have the diameter one, `Y` is the activity per unit volume, and the pressure is divided by $k_{\rm B}T$. Complex activities are allowed up to $\lvert Y\rvert=\lvert Y_{\rm c}\rvert$.

## The solver

[solver](solver/__init__.py) contains the calculation of the equation of state from the critical droplets, on which the programs in [calculations](../calculations/) build. It needs mpmath and SciPy as well:

```sh
pip install "critical-droplets[solver] @ git+https://github.com/Ailun-Zhang/3d-ising-hard-spheres"
```

If you use a result, please cite the paper from which it comes: the equation of state, the decay rate, and the pressure of hard spheres are in paper [1](../papers/1_ising_from_hard_spheres/README.md), their derivation in paper [2](../papers/2_critical_droplets/README.md).
