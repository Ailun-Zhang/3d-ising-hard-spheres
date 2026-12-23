/* Coefficients |b_n| of the activity series p(Y) = sum_n b_n Y^n of hard spheres with diameter 1 in d dimensions, by growth of random clusters (analysis: cluster_series.py).
 *
 * By Penrose's identity |b_n| counts, with a definite weight, the clusters of n particles that are ordered in generations: particle 1 is generation 0, every particle of a generation
 * overlaps at least one of the generation before, and particles of the same generation do not overlap.  Such a cluster grows particle by particle.  Each particle gets a random number of
 * children with a Poisson distribution of mean mu, placed at random in the unit ball around it.  A child is not allowed to overlap another child of its generation, or a particle of
 * the present generation that comes before its parent.  The probability P_n to end with exactly n particles is
 *
 *     P_n = exp(-mu n) (mu/v)^(n-1) n |b_n|,      v = volume of the unit ball.
 *
 * N clusters grow at the same time.  When fewer than half of them are left, the survivors are copied.  P_n is measured from the last particle with children, because all others then
 * have none with the known probability exp(-mu q), where q is their number.
 *
 * Usage: cluster_series d nmax N mu repetitions seed        prints one line |b_1| ... |b_nmax| for each repetition
 * Build: gcc -std=gnu99 -O3 -ffast-math cluster_series.c -o cluster_series -lm        (-DD=6 for d = 5 and 6)
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t s[4];                                                               /* random numbers: xoshiro256++ */
static uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static uint64_t next(void) {
    uint64_t r = rotl(s[0] + s[3], 23) + s[0], t = s[1] << 17;
    s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
    return r;
}
static double uniform(void) { return ((next() >> 11) + 0.5) * 1.1102230246251565e-16; }
static void seed(uint64_t z) {
    for (int i = 0; i < 4; i++) {
        uint64_t t = (z += 0x9e3779b97f4a7c15ULL);
        t = (t ^ (t >> 30)) * 0xbf58476d1ce4e5b9ULL;
        t = (t ^ (t >> 27)) * 0x94d049bb133111ebULL;
        s[i] = t ^ (t >> 31);
    }
}

#ifndef D
#define D 4                                                                         /* number of coordinates; those beyond d are zero */
#endif
static int S;                                                                       /* room for one coordinate of a cluster */
static void ball(int d, float *c) {                                                 /* uniform in the unit ball */
    float r;
    do {
        r = 0;
        for (int i = 0; i < D; i++) { c[i] = i < d ? (float)(2 * uniform() - 1) : 0; r += c[i] * c[i]; }
    } while (r >= 1);
}
static float closest(const float *x, int n, const float *c) {                       /* square of the distance of c to the closest of n particles */
    float m = 9;
    for (int j = 0; j < n; j++) {
        float r = 0;
        for (int i = 0; i < D; i++) { float a = x[i * S + j] - c[i]; r += a * a; }
        m = r < m ? r : m;
    }
    return m;
}

int main(int argc, char **argv) {
    if (argc != 7) { fprintf(stderr, "usage: cluster_series d nmax N mu repetitions seed\n"); return 1; }
    int d = atoi(argv[1]), nmax = atoi(argv[2]), N = atoi(argv[3]), repetitions = atoi(argv[5]);
    double mu = atof(argv[4]), v = pow(M_PI, 0.5 * d) / tgamma(1 + 0.5 * d), poisson[64], childless[256], *P = malloc(8 * (nmax + 1));
    seed(strtoull(argv[6], 0, 10));
    S = (nmax + 15) / 8 * 8;
    float *X = malloc(sizeof(float) * D * N * S);
    int *first = malloc(4 * N), *second = malloc(4 * N), *size = malloc(4 * N), *alive = malloc(4 * N);                       /* present generation: particles first ... second - 1 */
    for (double p = exp(-mu), c = 0, i = 0; i < 64; i++) { c += p; poisson[(int)i] = c; p *= mu / (i + 1); }
    poisson[63] = 2;
    for (int i = 0; i < 256; i++) childless[i] = exp(-mu * i);

    for (int repetition = 0; repetition < repetitions; repetition++) {
        double Z = 1;                                                               /* probability that a cluster survives, in units of the number that is left */
        memset(P, 0, 8 * (nmax + 1));
        P[1] = childless[1];
        for (int k = 0; k < N; k++) { float *x = X + D * (size_t)k * S; for (int j = 0; j < D; j++) x[j * S] = 0; first[k] = 0; second[k] = size[k] = alive[k] = 1; }
        for (int t = 0; t < nmax; t++) {                                            /* particle t of every cluster gets its children */
            int left = 0;
            for (int k = 0; k < N; k++) {
                if (!alive[k]) continue;
                float *x = X + D * (size_t)k * S, c[D];
                double u = uniform();
                int children = 0, n = size[k], i;
                while (u > poisson[children]) children++;
                alive[k] = 0;
                if (n + children > nmax) continue;
                for (i = 0; i < children; i++) {
                    ball(d, c);
                    for (int j = 0; j < D; j++) c[j] += x[j * S + t];
                    if (closest(x + first[k], t - first[k], c) < 1 || closest(x + second[k], n - second[k], c) < 1) break;
                    for (int j = 0; j < D; j++) x[j * S + n] = c[j];
                    n++;
                }
                if (i < children) continue;
                int waiting = n - t - 1;
                size[k] = n;
                if (children) P[n] += Z / N * childless[waiting];
                if (!waiting) continue;
                if (t + 1 == second[k]) { first[k] = second[k]; second[k] = n; }
                alive[k] = 1;
                left++;
            }
            if (!left) break;
            if (2 * left > N) continue;
            Z *= (double)left / N;
            double position = uniform(), sum = 0, share = (double)N / left;
            int empty = 0;
            for (int k = 0; k < N; k++) {                                           /* alive[k] becomes the number of copies; new copies are marked by -1 */
                if (alive[k] != 1) continue;
                sum += share;
                int copies = 0;
                while (position < sum) { copies++; position += 1; }
                for (int i = 1; i < copies; i++) {
                    while (empty < N && alive[empty]) empty++;
                    if (empty == N) break;
                    int a = first[k], length = 4 * (size[k] - a);
                    float *to = X + D * (size_t)empty * S + a, *from = X + D * (size_t)k * S + a;
                    for (int j = 0; j < D; j++) memcpy(to + j * S, from + j * S, length);
                    first[empty] = a; second[empty] = second[k]; size[empty] = size[k]; alive[empty] = -1;
                }
            }
            for (int k = 0; k < N; k++) if (alive[k] == -1) alive[k] = 1;
        }
        for (int n = 1; n <= nmax; n++) printf(n < nmax ? "%.10e " : "%.10e\n", P[n] * exp(mu * n) * pow(v / mu, n - 1) / n);
    }
    return 0;
}
