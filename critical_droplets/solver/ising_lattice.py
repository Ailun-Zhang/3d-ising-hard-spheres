"""Known properties of the Ising model on the simple cubic lattice at zero field below T_c, and the density of large droplets with the constant C = 1.

A droplet of the minority phase with radius R changes the magnetization by mu = 2 m (4 pi/3) R^3 and costs 4 pi Sigma R^2 = 3w, w = (4 pi/3) Sigma R^2.
In equilibrium at zero field the droplets have the density (per site and unit of mu)

    rho(mu) = C(w) rho_0(mu),      rho_0 = w^(19/6) e^(-3w)/[8 (3 pi)^(1/2) mu R^3],

and C(w) -> C is the constant in the density of critical droplets: the saddle point of the integral over R at reversed field lies at the radius
of the critical droplet, where 3w - 2w = w remains.
"""
import numpy as np

# interface tension of the (001) plane per k_B T and its error: M. Caselle, M. Hasenbusch, M. Panero, JHEP 09 (2007) 117, Table 6
SIGMA = {0.223952: (0.0046397, 0.0000017), 0.226102: (0.0105255, 0.0000011), 0.227202: (0.0138220, 0.0000017), 0.230002: (0.0228068, 0.0000012),
         0.236025: (0.044019, 0.000009), 0.24: (0.058913, 0.000005)}


def magnetization(beta):
    """A. L. Talapov, H. W. J. Bloete, J. Phys. A 29, 5727 (1996)"""
    t = 1 - 0.2216544 / beta
    return t**0.32694109 * (1.6919045 - 0.34357731 * t**0.50842026 - 0.42572366 * t)


def radius(mu, m):
    return (mu / (2 * m * 4 * np.pi / 3))**(1 / 3)


def barrier(R, sigma):
    return 4 * np.pi / 3 * sigma * R**2


def ln_rho0(mu, m, sigma):
    R = radius(mu, m)
    w = barrier(R, sigma)
    return 19 / 6 * np.log(w) - 3 * w - np.log(8 * np.sqrt(3 * np.pi) * mu * R**3)
