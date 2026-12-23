# Calculations

## Repeat the numbers of the papers

```sh
pip install -r requirements.txt
python reproduce.py                    # 15 min: 101 programs, 561 comparisons with the printed values
python reproduce.py --paper 3          # one paper: 2 min
python reproduce.py --figures          # all figures: 2 min
python reproduce.py --full -j 3        # also the long calculations: 2 h, up to 3 GB of memory for one program
```

`--list` prints the commands, and `--only WORD` runs only programs whose command contains the word.

## The programs

One folder per question. Every program starts with a description of what it computes, how to run it, and how long it takes. Run the programs from the root of the repository; they write to `build/`. The pages of the [papers](../README.md#the-papers) list the programs in the order of the text.

| Folder | Question | Start with |
|---|---|---|
| [exponents](exponents/) | Which critical exponents belong to a magnet whose droplets are hard spheres? 2 to 3.5 dimensions, nothing measured | [direct.py](exponents/direct.py) |
| [yang_lee_edge](yang_lee_edge/) | Is the gas of droplets critical at the Yang–Lee edge? Hard spheres at negative activity, solvable cases, the two-dimensional field theory | [two_dimensions.py](yang_lee_edge/two_dimensions.py) |
| [equation_of_state](equation_of_state/) | What is the magnetization at all temperatures and fields? | [comparison.py](equation_of_state/comparison.py) |
| [droplets](droplets/) | How many critical droplets are there, how fast does the metastable state decay, and how close do two droplets come? Field theory to three loops, counts, contact | [three_loop/weight.py](droplets/three_loop/weight.py) |
| [dimensions](dimensions/) | Hard spheres and the gap exponent between one and four dimensions | [gap_exponent.py](dimensions/gap_exponent.py) |
| [complex_temperature](complex_temperature/) | Where does the edge go when the temperature is turned from above to below $T_{\rm c}$ in the complex plane? | [finite_size_law.py](complex_temperature/finite_size_law.py) |
| [simulation](simulation/README.md) | What do simulations of three lattice models give? | [README](simulation/README.md) |
| [bubbles_and_mesons](bubbles_and_mesons/) | At which distances do two bubbles of the true vacuum appear? | [spin_chain/distances.py](bubbles_and_mesons/spin_chain/distances.py) |
| [hard_cubes](hard_cubes/) | Where are the zeros of the metastable state at low temperature? | [zeros.py](hard_cubes/zeros.py) |
| [hard_bodies](hard_bodies/) | Do hard bodies of fluctuating size and shape behave like equal bodies? | [rods.py](hard_bodies/rods.py) |
| [bethe_lattice](bethe_lattice/) | Which coefficients of the high-field expansion are positive? | [coefficients.py](bethe_lattice/coefficients.py) |
| [false_vacuum](false_vacuum/) | How fast does the false vacuum of a cubic potential decay, and where is its energy singular? One and two dimensions | [decay_rate.py](false_vacuum/decay_rate.py) |

The programs share the solver of the equation of state in [critical_droplets/solver](../critical_droplets/solver/__init__.py), and the inputs and printed values in [data/numbers.toml](../data/numbers.toml).
