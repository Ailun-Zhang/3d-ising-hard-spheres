/* bcmc.c - Monte Carlo of the Blume-Capel model on a helical simple-cubic torus, homogeneous field h.
 *
 *   weight  exp( beta * sum_<xy> s_x s_y - D * sum_x s_x^2 + h * sum_x s_x ),   s_x in {-1,0,1}
 *
 * Geometry: V sites n = 0..V-1 on a ring, neighbors n+-1, n+-a, n+-b (mod V), a and b odd, V a multiple of 64.
 *   With a = L+1, b = a*L+1, V ~ b*L this is a simple cubic lattice wrapped on a slightly sheared torus whose
 *   shortest non-contractible vectors all have length ~L; bulk quantities differ from the L^3 torus only by
 *   terms of order exp(-L/xi).
 * Updates: (i) checkerboard heat bath over all three states, 32 sites per AVX2 vector, probabilities resolved
 *   to 32 bits (byte-sliced comparison); (ii) Swendsen-Wang clusters of the nonzero spins, bond probability
 *   1-exp(-2 beta); every cluster of c sites takes the sign +- with probability exp(+-h c)/(2 cosh h c)
 *   (the ghost spin summed out exactly).  Both leave the weight invariant.
 * Random numbers: 4 independent xoshiro256++ generators in one AVX2 register, seeded through splitmix64.
 *
 * Output: raw float64 records, one per bin (layout: see NREC below), after a 2048-byte JSON header (one file per run).
 */
#define _GNU_SOURCE
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define VERSION "bcmc-1.1"
typedef __m256i v32;

typedef struct { v32 s0, s1, s2, s3; } rng_t;

static uint64_t sm_state;
static uint64_t splitmix(void) {
    uint64_t z = (sm_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(rng_t *r, uint64_t seed) {
    sm_state = seed ^ 0x5851f42d4c957f2dULL;
    sm_state = splitmix();
    sm_state ^= splitmix() << 1;
    uint64_t w[16];
    for (int i = 0; i < 16; i++) w[i] = splitmix();
    r->s0 = _mm256_loadu_si256((v32 *)(w + 0));
    r->s1 = _mm256_loadu_si256((v32 *)(w + 4));
    r->s2 = _mm256_loadu_si256((v32 *)(w + 8));
    r->s3 = _mm256_loadu_si256((v32 *)(w + 12));
}
static inline __attribute__((always_inline)) v32 rnd(rng_t *r) {
    v32 sum = _mm256_add_epi64(r->s0, r->s3);
    v32 res = _mm256_add_epi64(_mm256_or_si256(_mm256_slli_epi64(sum, 23), _mm256_srli_epi64(sum, 41)), r->s0);
    v32 t = _mm256_slli_epi64(r->s1, 17);
    r->s2 = _mm256_xor_si256(r->s2, r->s0);
    r->s3 = _mm256_xor_si256(r->s3, r->s1);
    r->s1 = _mm256_xor_si256(r->s1, r->s2);
    r->s0 = _mm256_xor_si256(r->s0, r->s3);
    r->s2 = _mm256_xor_si256(r->s2, t);
    r->s3 = _mm256_or_si256(_mm256_slli_epi64(r->s3, 45), _mm256_srli_epi64(r->s3, 19));
    return res;
}
static rng_t RNG;
static uint32_t rbuf[8] __attribute__((aligned(32)));
static int rpos = 8;
static inline uint32_t rnd32(void) {
    if (rpos == 8) { _mm256_store_si256((v32 *)rbuf, rnd(&RNG)); rpos = 0; }
    return rbuf[rpos++];
}

/* ---------------------------------------------------------------- lattice */
static long V, H, A_, B_, ap, bp, PAD;
static uint8_t *E, *O;          /* sublattices, value u = s+1 in {0,1,2}, with halo */
static long offE[6], offO[6];   /* neighbor offsets of even sites (into O), odd sites (into E) */
static double beta_, D_, h_;

typedef struct { v32 t0[4], t1[4]; } tab_t;   /* byte k (3 = most significant) of the thresholds, indexed by U */
static tab_t TAB;

static uint32_t to32(long double p) {
    long double x = p * 4294967296.0L;
    if (x < 0) x = 0;
    if (x > 4294967295.0L) x = 4294967295.0L;
    return (uint32_t)(x + 0.5L > 4294967295.0L ? 4294967295.0L : floorl(x + 0.5L));
}
static void make_tables(void) {
    uint8_t b0[4][32], b1[4][32];
    memset(b0, 0, sizeof b0); memset(b1, 0, sizeof b1);
    for (int U = 0; U <= 12; U++) {
        long double S = U - 6;
        long double wp = expl((long double)beta_ * S + h_ - D_), wm = expl(-(long double)beta_ * S - h_ - D_);
        long double Z = 1.0L + wp + wm;
        uint32_t t0 = to32(wm / Z), t1 = to32((wm + 1.0L) / Z);
        for (int k = 0; k < 4; k++) {
            b0[k][U] = b0[k][U + 16] = (t0 >> (8 * k)) & 255;
            b1[k][U] = b1[k][U + 16] = (t1 >> (8 * k)) & 255;
        }
    }
    for (int k = 0; k < 4; k++) {
        TAB.t0[k] = _mm256_loadu_si256((v32 *)b0[k]);
        TAB.t1[k] = _mm256_loadu_si256((v32 *)b1[k]);
    }
}
static void halo(uint8_t *A) {
    if (PAD <= H) {
        memcpy(A + H, A, PAD);
        memcpy(A - PAD, A + H - PAD, PAD);
    } else {
        for (long k = 0; k < PAD; k++) { A[H + k] = A[k % H]; A[-1 - k] = A[H - 1 - (k % H)]; }
    }
}
#define GE(r, t) _mm256_cmpeq_epi8(_mm256_max_epu8(r, t), r)

static __attribute__((noinline)) void half(uint8_t *restrict X, const uint8_t *restrict Y, const long *o) {
    rng_t r = RNG;
    const v32 t03 = TAB.t0[3], t13 = TAB.t1[3], zero = _mm256_setzero_si256();
    const uint8_t *y0 = Y + o[0], *y1 = Y + o[1], *y2 = Y + o[2], *y3 = Y + o[3], *y4 = Y + o[4], *y5 = Y + o[5];
#define LD(p) _mm256_loadu_si256((const v32 *)(p))
    for (long i = 0; i < H; i += 32) {
        v32 U = _mm256_add_epi8(_mm256_add_epi8(_mm256_add_epi8(LD(y0 + i), LD(y1 + i)),
                                                _mm256_add_epi8(LD(y2 + i), LD(y3 + i))),
                                _mm256_add_epi8(LD(y4 + i), LD(y5 + i)));
        v32 rr = rnd(&r);
        v32 a = _mm256_shuffle_epi8(t03, U), c = _mm256_shuffle_epi8(t13, U);
        v32 g0 = GE(rr, a), g1 = GE(rr, c);
        v32 e0 = _mm256_cmpeq_epi8(rr, a), e1 = _mm256_cmpeq_epi8(rr, c);
        v32 any = _mm256_or_si256(e0, e1);
        if (__builtin_expect(!_mm256_testz_si256(any, any), 0)) {
            for (int k = 2; k >= 0; k--) {
                rr = rnd(&r);
                a = _mm256_shuffle_epi8(TAB.t0[k], U);
                c = _mm256_shuffle_epi8(TAB.t1[k], U);
                g0 = _mm256_blendv_epi8(g0, GE(rr, a), e0);
                g1 = _mm256_blendv_epi8(g1, GE(rr, c), e1);
                e0 = _mm256_and_si256(e0, _mm256_cmpeq_epi8(rr, a));
                e1 = _mm256_and_si256(e1, _mm256_cmpeq_epi8(rr, c));
                any = _mm256_or_si256(e0, e1);
                if (_mm256_testz_si256(any, any)) break;
            }
        }
        _mm256_store_si256((v32 *)(X + i), _mm256_sub_epi8(zero, _mm256_add_epi8(g0, g1)));
    }
    RNG = r;
    halo(X);
}
static inline void sweep(void) { half(E, O, offE); half(O, E, offO); }

static long hsum64(v32 x) {
    uint64_t t[4]; _mm256_storeu_si256((v32 *)t, x);
    return (long)(t[0] + t[1] + t[2] + t[3]);
}
static __attribute__((noinline)) void measure(long *M, long *En, long *N2) {
    v32 zero = _mm256_setzero_si256(), one = _mm256_set1_epi8(1), six = _mm256_set1_epi8(6);
    v32 am = zero, ae = zero, az = zero;
    const long *o = offE;
    for (long i = 0; i < H; i += 32) {
        v32 x = _mm256_load_si256((const v32 *)(E + i)), y = _mm256_load_si256((const v32 *)(O + i));
        v32 U = _mm256_add_epi8(_mm256_add_epi8(_mm256_add_epi8(LD(O + i + o[0]), LD(O + i + o[1])),
                                                _mm256_add_epi8(LD(O + i + o[2]), LD(O + i + o[3]))),
                                _mm256_add_epi8(LD(O + i + o[4]), LD(O + i + o[5])));
        v32 pr = _mm256_add_epi8(_mm256_sign_epi8(_mm256_sub_epi8(U, six), _mm256_sub_epi8(x, one)), six);
        ae = _mm256_add_epi64(ae, _mm256_sad_epu8(pr, zero));
        am = _mm256_add_epi64(am, _mm256_sad_epu8(_mm256_add_epi8(x, y), zero));
        v32 z = _mm256_add_epi8(_mm256_and_si256(_mm256_cmpeq_epi8(x, one), one),
                                _mm256_and_si256(_mm256_cmpeq_epi8(y, one), one));
        az = _mm256_add_epi64(az, _mm256_sad_epu8(z, zero));
    }
    *M = hsum64(am) - V;
    *En = hsum64(ae) - 6 * H;
    *N2 = V - hsum64(az);
}

/* ---------------------------------------------------------------- Swendsen-Wang with field */
static int32_t *par, *cnt;
static uint8_t *fE, *fO, *nu;
static uint32_t Pb;
#define NTAB 4096
static uint32_t pplus[NTAB];
static double thn[NTAB];

static void sw_tables(void) {
    Pb = to32(-expm1l(-2.0L * beta_));
    for (int c = 0; c < NTAB; c++) {
        pplus[c] = to32(1.0L / (1.0L + expl(-2.0L * h_ * c)));
        thn[c] = tanh(h_ * c);
    }
}
static inline __attribute__((always_inline)) v32 bern(rng_t *r, const v32 *p) {   /* all-ones with probability Pb/2^32 */
    v32 rr = rnd(r), g = GE(rr, p[3]), e = _mm256_cmpeq_epi8(rr, p[3]);
    if (!_mm256_testz_si256(e, e))
        for (int k = 2; k >= 0; k--) {
            rr = rnd(r);
            g = _mm256_blendv_epi8(g, GE(rr, p[k]), e);
            e = _mm256_and_si256(e, _mm256_cmpeq_epi8(rr, p[k]));
            if (_mm256_testz_si256(e, e)) break;
        }
    return _mm256_xor_si256(g, _mm256_set1_epi8(-1));
}
static __attribute__((noinline)) void bonds(uint8_t *f, const uint8_t *X, const uint8_t *Y, long o0, long o1, long o2) {
    rng_t r = RNG;
    v32 p[4], one = _mm256_set1_epi8(1), b1 = _mm256_set1_epi8(1), b2 = _mm256_set1_epi8(2), b4 = _mm256_set1_epi8(4);
    for (int k = 0; k < 4; k++) p[k] = _mm256_set1_epi8((char)((Pb >> (8 * k)) & 255));
    for (long i = 0; i < H; i += 32) {
        v32 x = _mm256_load_si256((const v32 *)(X + i));
        v32 isz = _mm256_cmpeq_epi8(x, one);
        v32 q0 = _mm256_andnot_si256(isz, _mm256_cmpeq_epi8(x, LD(Y + i + o0)));
        v32 q1 = _mm256_andnot_si256(isz, _mm256_cmpeq_epi8(x, LD(Y + i + o1)));
        v32 q2 = _mm256_andnot_si256(isz, _mm256_cmpeq_epi8(x, LD(Y + i + o2)));
        q0 = _mm256_and_si256(_mm256_and_si256(q0, bern(&r, p)), b1);
        q1 = _mm256_and_si256(_mm256_and_si256(q1, bern(&r, p)), b2);
        q2 = _mm256_and_si256(_mm256_and_si256(q2, bern(&r, p)), b4);
        _mm256_store_si256((v32 *)(f + i), _mm256_or_si256(_mm256_or_si256(q0, q1), q2));
    }
    RNG = r;
}
static inline int32_t find(int32_t *p, int32_t x) {
    while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; }
    return x;
}
static inline int32_t link_(int32_t *p, int32_t r, long m) {
    int32_t q = find(p, (int32_t)m);
    if (q == r) return r;
    if (q < r) { p[r] = q; return q; }
    p[q] = r; return r;
}
/* K[0..3] = conditional cumulants 1..4 of the magnetisation given the clusters; K[4] = largest cluster */
static __attribute__((noinline)) void sw(double *K) {
    int32_t *p = par;
    bonds(fE, E, O, 0, ap, bp);
    bonds(fO, O, E, 1, ap + 1, bp + 1);
    for (long n = 0; n < V; n++) p[n] = (int32_t)n;
    memset(cnt, 0, sizeof(int32_t) * V);
    for (long i = 0; i < H; i++) {
        uint8_t f = fE[i];
        if (f) {
            long n = 2 * i; int32_t r = find(p, (int32_t)n);
            if (f & 1) r = link_(p, r, n + 1);
            if (f & 2) { long m = n + A_; if (m >= V) m -= V; r = link_(p, r, m); }
            if (f & 4) { long m = n + B_; if (m >= V) m -= V; r = link_(p, r, m); }
        }
        f = fO[i];
        if (f) {
            long n = 2 * i + 1; int32_t r = find(p, (int32_t)n);
            if (f & 1) { long m = n + 1; if (m >= V) m -= V; r = link_(p, r, m); }
            if (f & 2) { long m = n + A_; if (m >= V) m -= V; r = link_(p, r, m); }
            if (f & 4) { long m = n + B_; if (m >= V) m -= V; r = link_(p, r, m); }
        }
    }
    for (long n = 0; n < V; n++) { int32_t q = p[p[n]]; p[n] = q; cnt[q]++; }
    double k1 = 0, k2 = 0, k3 = 0, k4 = 0; long cmax = 0;
    for (long i = 0; i < H; i++) {
        for (int j = 0; j < 2; j++) {
            long n = 2 * i + j; uint8_t *X = j ? O : E; int32_t q = p[n];
            if (q == n) {
                if (X[i] == 1) { nu[n] = 1; continue; }
                long c = cnt[n]; double t; uint32_t pp;
                if (c < NTAB) { t = thn[c]; pp = pplus[c]; }
                else { t = tanh(h_ * c); pp = to32(1.0L / (1.0L + expl(-2.0L * h_ * c))); }
                double w = (1 - t) * (1 + t), dc = (double)c, c2 = dc * dc;
                k1 += dc * t; k2 += c2 * w; k3 -= 2 * c2 * dc * t * w; k4 += c2 * c2 * w * (6 * t * t - 2);
                if (c > cmax) cmax = c;
                nu[n] = rnd32() < pp ? 2 : 0;
                X[i] = nu[n];
            } else X[i] = nu[q];
        }
    }
    halo(E); halo(O);
    K[0] = k1; K[1] = k2; K[2] = k3; K[3] = k4; K[4] = (double)cmax;
}

static double now(void) { struct timespec t; clock_gettime(CLOCK_REALTIME, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

/* record layout: [0] n_local; [1..20] sums of moments of m=M-M0 (|M| if h=0), e=E-E0, q=N2-N0:
 *   m e q  mm me ee mq eq qq  mmm mme mee eee mmq meq  mmmm mmme mmee meee eeee
 * [21] n_sw; [22..32] sums with k=K1-M0:  k k^2 k^3 k^4 K2 K2k K2k^2 K2^2 K3 K3k K4 ; [33] sum of largest cluster;
 * [34] sum of raw sign flips of M (diagnostic: number of measurements with M<0) ; [35] wall seconds of the bin */
#define NREC 36

int main(int argc, char **argv) {
    if (argc < 15) {
        fprintf(stderr, "usage: bcmc out beta D h L nl nc ntherm binsec tmax deadline_epoch seed absflag tag [a b V]\n"
                        "  nl = heat-bath sweeps between measurements, nc = measurements per SW step (0: SW only, <0: |nc|, no SW)\n");
        return 2;
    }
    if (!__builtin_cpu_supports("avx2")) { fprintf(stderr, "no avx2 on this host\n"); return 3; }
    const char *out = argv[1];
    beta_ = atof(argv[2]); D_ = atof(argv[3]); h_ = atof(argv[4]);
    long L = atol(argv[5]); int nl = atoi(argv[6]), nc = atoi(argv[7]); long ntherm = atol(argv[8]);
    double binsec = atof(argv[9]), tmax = atof(argv[10]), deadline = atof(argv[11]);
    uint64_t seed = strtoull(argv[12], 0, 10); int absflag = atoi(argv[13]); const char *tag = argv[14];
    double tstart = now();
    if (deadline > 0 && tstart + 0.25 * tmax > deadline) { fprintf(stderr, "deadline too close, not started\n"); return 0; }
    if (argc >= 18) { A_ = atol(argv[15]); B_ = atol(argv[16]); V = atol(argv[17]); }
    else { A_ = L + 1 - (L & 1); if (!(A_ & 1)) A_++; B_ = A_ * L + 1; if (!(B_ & 1)) B_++; V = 64 * lround((double)B_ * L / 64.0); }
    if (!(A_ & 1) || !(B_ & 1) || V % 64 || V >= 2147483647L) { fprintf(stderr, "bad geometry\n"); return 2; }
    H = V / 2; ap = (A_ - 1) / 2; bp = (B_ - 1) / 2; PAD = ((bp + 1 + 64 + 31) / 32) * 32;
    long oe[6] = {0, -1, ap, -ap - 1, bp, -bp - 1}, oo[6] = {1, 0, ap + 1, -ap, bp + 1, -bp};
    memcpy(offE, oe, sizeof oe); memcpy(offO, oo, sizeof oo);
    uint8_t *mem;
    if (posix_memalign((void **)&mem, 4096, 2 * (H + 2 * PAD) + 8192)) return 4;
    E = mem + PAD; O = mem + (H + 2 * PAD) + PAD;
    if (nc >= 0) {
        if (posix_memalign((void **)&par, 4096, 4 * V) || posix_memalign((void **)&cnt, 4096, 4 * V) ||
            posix_memalign((void **)&fE, 64, H) || posix_memalign((void **)&fO, 64, H) || posix_memalign((void **)&nu, 64, V)) return 4;
    }
    rng_seed(&RNG, seed);
    make_tables(); sw_tables();
    memset(E, 2, H); memset(O, 2, H); halo(E); halo(O);
    int dosw = nc >= 0, nm = nc >= 0 ? nc : -nc;
    double K[5];
    for (long i = 0; i < ntherm; i++) { sweep(); if (dosw && i % 20 == 19) sw(K); }
    /* reference values from a short run */
    double a1 = 0, a2 = 0, a3 = 0; int nref = 40;
    for (int i = 0; i < nref; i++) {
        long M, En, N2; for (int k = 0; k < (nl > 0 ? nl : 1); k++) sweep();
        if (dosw && nm <= 2) sw(K);
        measure(&M, &En, &N2); if (absflag && M < 0) M = -M; a1 += M; a2 += En; a3 += N2;
    }
    double M0 = floor(a1 / nref), E0 = floor(a2 / nref), N0 = floor(a3 / nref);
    double tt = now() - tstart;
    char host[128]; gethostname(host, 127); host[127] = 0;
    char fn[2048]; snprintf(fn, sizeof fn, "%s.bin", out);
    FILE *fb = fopen(fn, "wbx"); if (!fb) { perror(fn); return 5; }
    static char hdr[2048]; memset(hdr, 32, sizeof hdr); int hl;
    hl = snprintf(hdr, sizeof hdr, "{\"version\":\"%s\",\"tag\":\"%s\",\"beta\":%.17g,\"D\":%.17g,\"h\":%.17g,\"L\":%ld,\"a\":%ld,\"b\":%ld,\"V\":%ld,"
                "\"nl\":%d,\"nc\":%d,\"ntherm\":%ld,\"seed\":%llu,\"absflag\":%d,\"M0\":%.17g,\"E0\":%.17g,\"N0\":%.17g,\"nrec\":%d,"
                "\"host\":\"%s\",\"t_therm\":%.3f,\"t_start\":%.3f}",
            VERSION, tag, beta_, D_, h_, L, A_, B_, V, nl, nc, ntherm, (unsigned long long)seed, absflag, M0, E0, N0, NREC, host, tt, tstart);
    if (hl < 0 || hl >= 2047) return 5;
    hdr[hl] = ' '; hdr[2047] = '\n';
    if (fwrite(hdr, 1, sizeof hdr, fb) != sizeof hdr) return 6;
    fflush(fb);
    /* cycles per bin from a timing of a few cycles */
    double t0 = now(); int ntime = 0;
    do { for (int j = 0; j < nm; j++) { long M, En, N2; for (int k = 0; k < nl; k++) sweep(); measure(&M, &En, &N2); }
         if (dosw) sw(K);
         ntime++; } while (now() - t0 < 0.02 * binsec);
    long cyc = lround(binsec / ((now() - t0) / ntime)); if (cyc < 1) cyc = 1;
    double rec[NREC]; long nb = 0;
    for (;;) {
        double tb = now();
        if (tb - tstart + binsec > tmax * 1.02) break;
        if (deadline > 0 && tb + binsec > deadline) break;
        memset(rec, 0, sizeof rec);
        for (long c = 0; c < cyc; c++) {
            for (int j = 0; j < nm; j++) {
                long M, En, N2; for (int k = 0; k < nl; k++) sweep();
                measure(&M, &En, &N2);
                if (M < 0) { rec[34] += 1; if (absflag) M = -M; }
                double m = M - M0, e = En - E0, q = N2 - N0, mm = m * m, ee = e * e, me = m * e;
                rec[0] += 1;
                rec[1] += m; rec[2] += e; rec[3] += q;
                rec[4] += mm; rec[5] += me; rec[6] += ee; rec[7] += m * q; rec[8] += e * q; rec[9] += q * q;
                rec[10] += mm * m; rec[11] += mm * e; rec[12] += m * ee; rec[13] += ee * e; rec[14] += mm * q; rec[15] += me * q;
                rec[16] += mm * mm; rec[17] += mm * me; rec[18] += mm * ee; rec[19] += me * ee; rec[20] += ee * ee;
            }
            if (dosw) {
                sw(K);
                double k = K[0] - M0, k2 = k * k;
                rec[21] += 1; rec[22] += k; rec[23] += k2; rec[24] += k2 * k; rec[25] += k2 * k2;
                rec[26] += K[1]; rec[27] += K[1] * k; rec[28] += K[1] * k2; rec[29] += K[1] * K[1];
                rec[30] += K[2]; rec[31] += K[2] * k; rec[32] += K[3]; rec[33] += K[4];
            }
        }
        rec[35] = now() - tb;
        if (fwrite(rec, sizeof(double), NREC, fb) != NREC) { perror("fwrite"); return 6; }
        fflush(fb); nb++;
    }
    fclose(fb);
    fprintf(stderr, "%s done bins=%ld cyc=%ld wall=%.1f\n", tag, nb, cyc, now() - tstart);
    return 0;
}
