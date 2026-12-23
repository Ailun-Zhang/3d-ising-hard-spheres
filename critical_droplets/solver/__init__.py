"""Equation of state from the critical droplets: the solver on which the programs in calculations/ build.  It needs mpmath and SciPy.

linear_system.py   equation of state for given exponents and a given law of the droplets, order by order
function.py        a solution as a function of temperature and field, universal ratios
gas.py             gas of critical droplets: density, contact distance, activity, pressure
edge.py            the Yang-Lee edge on two routes: free energy of the droplets, strength of the singularity, and the two conditions of hard spheres
bubble.py          the critical droplet of phi^4 theory
ising_lattice.py   known properties of the Ising model on the simple cubic lattice
inputs.py          data/numbers.toml, folders

t, h, M       reduced temperature (t < 0: ordered phase), field, magnetization
beta, Delta   exponents, M = B (-t)^beta at h -> 0+ and Delta = beta + gamma; d nu = beta + Delta
X = |h|/|t|^Delta;  y = C^- |h|/(B |t|^Delta) is the field in units of its natural scale below T_c
w             barrier of the critical droplet in units of k_B T:  w = a/y^2 (d = 3), w = A/X^(d-1) in the units of linear_system.py
R, xi, Sigma  radius of the critical droplet, second-moment correlation length of the ordered phase, interface tension over k_B T
Y, p          activity and pressure of the droplets in units of their contact distance d_c; hard spheres have a critical point at Y_c < 0 with the pressure p_c
"""
try:
    import mpmath
    import scipy
except ModuleNotFoundError as error:
    raise ModuleNotFoundError('critical_droplets.solver needs mpmath and SciPy: pip install mpmath scipy') from error
