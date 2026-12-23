# The 3D Ising critical point from hard spheres

**Alan Zhang** · McMaster University and Perimeter Institute for Theoretical Physics

[![Lean proofs](https://github.com/Ailun-Zhang/3d-ising-hard-spheres/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Ailun-Zhang/3d-ising-hard-spheres/actions/workflows/lean.yml) [![Numerical results](https://github.com/Ailun-Zhang/3d-ising-hard-spheres/actions/workflows/results.yml/badge.svg?branch=main)](https://github.com/Ailun-Zhang/3d-ising-hard-spheres/actions/workflows/results.yml)

Reverse the field of a magnet just below its critical temperature. The old state survives until a droplet of the new one is large enough to grow. At complex field these droplets form a gas of hard spheres, and the critical point of this gas yields the critical exponents of the three-dimensional Ising model. [Nothing measured in a magnet is put in.](papers/1_ising_from_hard_spheres/README.md#what-goes-in)

[![One droplet in a magnet, a gas of hard spheres, and its critical point](papers/1_ising_from_hard_spheres/guide.png)](papers/1_ising_from_hard_spheres/README.md)

## Try it

```sh
python one_line.py
```

```text
gap exponent                      sharp walls   finite droplets   known
two dimensions,   hard disks         1.903          1.874          1.875
three dimensions, hard spheres       1.575          1.564          1.5635
```

The [complete calculation](calculations/exponents/direct.py) takes a minute and gives both exponents, Δ = 1.563(5) and ν = 0.630(1).

## Use it

```sh
pip install git+https://github.com/Ailun-Zhang/3d-ising-hard-spheres
```

```python
from critical_droplets import magnetization

magnetization(t=-0.5, h=0.02)          # 0.813085, equation of state of the 3D Ising class
```

[More functions, units, errors, and an example with measured data](critical_droplets/README.md)

## The papers

[![Map of the seven papers: three theorems lead to the core, one paper follows from it, one is a solvable counterpart](papers/map.png)](papers/map.py)

1. [The 3D Ising Critical Point from Hard Spheres](papers/1_ising_from_hard_spheres/README.md) · **start here**
2. [Critical droplets as hard spheres: Exponents and equation of state of the Ising universality class](papers/2_critical_droplets/README.md)
3. [Mesons Set the Distance between Vacuum Bubbles](papers/3_bubbles_and_mesons/README.md)
4. [Hard cubes and the end of the metastable state in the Ising model](papers/4_hard_cubes/README.md)
5. [Positivity of the high-field expansion of the Ising model on the Bethe lattice](papers/5_bethe_lattice/README.md)
6. [Hard bodies of fluctuating size and shape near their critical point](papers/6_hard_bodies/README.md)
7. [The false vacuum of φ³ theory is an equilibrium state](papers/7_false_vacuum/README.md)

Each page has the PDF, the DOI, the BibTeX entry, and the program behind every figure, table, and number.

## Check it

- [Repeat the numbers](calculations/README.md) of all papers: `python reproduce.py`, 15 minutes.
- [Formal proofs](lean/README.md) in Lean 4 of all numbered theorems, with their premises.
- [Data](data/README.md) and their sources.

[How to cite](CITATION.cff) · [MIT License](LICENSE)
