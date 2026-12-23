"""Self-avoiding polygons in the plane, weighted by their area: a magnet whose critical droplets are hard objects at every field.

The free energy of a single closed wall is known in terms of the Airy function (C. Richard, A. J. Guttmann, I. Jensen, J. Phys. A 34, L495 (2001); J. Cardy, J. Phys. A 34, L665 (2001)).  On the two
routes to the same complex field it differs by

    F_0 - F = (f/2 pi) ln(1 + Y),      Y = e^(2 pi i/3) Ai(s)/Ai(e^(-2 pi i/3) s) = i e^(-w) [1 - 5/(18 w) + ...],      s = (3w/4)^(2/3),

the pressure of hard spheres in zero dimensions at the activity Y.  w is the barrier of a droplet and f the energy difference of the two phases.

(a) The connection formula of the Airy functions, 1 + Y = e^(i pi/3) Ai(e^(2 pi i/3) s)/Ai(e^(-2 pi i/3) s), at complex w.
(b) The weight of one droplet for large w.
(c) The critical points, Y = -1, are the zeros of Ai: w_n = (4/3) i j_n^(3/2) on the imaginary axis.  With arg w = pi (Delta - 1) for an edge at real field above T_c this gives Delta = 3/2,
    the exact gap exponent of the polygons.

    python calculations/yang_lee_edge/polygons.py            1 s
"""
from mpmath import airyai, airyaizero, exp, mp, mpc, mpf, pi

mp.dps = 30
TURN = exp(2j * pi / 3)


def activity(w):
    s = (3 * w / 4)**(mpf(2) / 3)
    return TURN * airyai(s) / airyai(s / TURN)


if __name__ == '__main__':
    points = [mpc(2, 1), mpc(3, 4), mpc(1, 6), mpc(10, 2)]
    print('(a) largest difference of the two sides %.0e' % max(abs(1 + activity(w) - exp(1j * pi / 3) * airyai((3 * w / 4)**(mpf(2) / 3) * TURN) / airyai((3 * w / 4)**(mpf(2) / 3) / TURN)) for w in points))
    print('(b) [Y/(i e^(-w)) - 1] w = %s at w = 10, 100, 1000;  -5/18 = %.5f' % (', '.join('%.5f' % mp.re((activity(w) / (1j * exp(-w)) - 1) * w) for w in (mpf(10), mpf(100), mpf(1000))), -5 / 18))
    w = [mpf(4) / 3 * 1j * (-airyaizero(n))**mpf(1.5) for n in (1, 2, 3)]
    print('(c) critical points w = %s;  Y + 1 there: %.0e;  Delta = 1 + arg w/pi = %.4f' % (', '.join('%.2f i' % x.imag for x in w), max(abs(1 + activity(x)) for x in w), 1 + mp.arg(w[0]) / pi))
