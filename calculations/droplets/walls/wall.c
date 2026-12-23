/* wall.c - spin-1/2 Ising model (d = 3: Lx x Ly x Lz, d = 2: Lx x Lz), periodic, zero field or constant field.
 *   mode slab: flat-histogram sampling of the total magnetisation M in [Mlo, Mhi) (weights learned with a 1/t Wang-Landau stage, then fixed);
 *              output: histogram of M per time block, ln W, records of all slice magnetisations S(z).
 *   mode pure: pure phase, M >= Mlo, field h; output: per block sums of 1, M, M^2, M^3, C(r) = sum_z S(z)S(z+r), M C(r), M^2 ... (all r).
 * Geometry: every slice z is a ring of b = Lx*Ly sites (d = 3; neighbors n+-1, n+-Lx mod b; Lx odd, Ly even) or b = Lx (d = 2, even);
 *   the slices are stacked periodically (Lz even).  Sublattice c: (n + z) mod 2 = c.  Lateral periods (Lx,-1), (0,Ly): no tilt along z.
 * Update: one byte per spin, u = s+1, 4 x xoshiro256++, thresholds resolved to 32 bits; block = one sublattice of one slice:
 *   Metropolis flips at the field h given the other sublattice, then the block is accepted with min(1, W(M')/W(M)).
 * Build: gcc -std=gnu99 -O3 -mavx2 -mbmi2 -mfma -funroll-loops wall.c -o wall -lm
 */
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _WIN32
#include <windows.h>
#endif

typedef __m256i v32;
typedef struct { v32 s0, s1, s2, s3; } rng_t;
static uint64_t sm_state;
static uint64_t splitmix(void) {
    uint64_t z = (sm_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL; return z ^ (z >> 31);
}
static void rng_seed(rng_t *r, uint64_t seed) {
    sm_state = seed ^ 0x5851f42d4c957f2dULL; sm_state = splitmix(); sm_state ^= splitmix() << 1;
    uint64_t w[16]; for (int i = 0; i < 16; i++) w[i] = splitmix();
    r->s0 = _mm256_loadu_si256((v32 *)(w + 0)); r->s1 = _mm256_loadu_si256((v32 *)(w + 4));
    r->s2 = _mm256_loadu_si256((v32 *)(w + 8)); r->s3 = _mm256_loadu_si256((v32 *)(w + 12));
}
static inline __attribute__((always_inline)) v32 rnd(rng_t *r) {
    v32 sum = _mm256_add_epi64(r->s0, r->s3);
    v32 res = _mm256_add_epi64(_mm256_or_si256(_mm256_slli_epi64(sum, 23), _mm256_srli_epi64(sum, 41)), r->s0);
    v32 t = _mm256_slli_epi64(r->s1, 17);
    r->s2 = _mm256_xor_si256(r->s2, r->s0); r->s3 = _mm256_xor_si256(r->s3, r->s1);
    r->s1 = _mm256_xor_si256(r->s1, r->s2); r->s0 = _mm256_xor_si256(r->s0, r->s3);
    r->s2 = _mm256_xor_si256(r->s2, t); r->s3 = _mm256_or_si256(_mm256_slli_epi64(r->s3, 45), _mm256_srli_epi64(r->s3, 19));
    return res;
}
static rng_t *RNG; static double ubuf[4]; static int upos = 4;
static double urand(void) {
    if (upos == 4) { uint64_t t[4]; _mm256_storeu_si256((v32 *)t, rnd(RNG)); for (int i = 0; i < 4; i++) ubuf[i] = ((double)(t[i] >> 12) + 0.5) * (1.0 / 4503599627370496.0); upos = 0; }
    return ubuf[upos++];
}
static int DIM; static long Lx, Ly, Lz, V, b_, H, PAD, STR;
static double beta_, hf;
typedef struct { v32 t[4]; } tab_t;
static tab_t *TAB;
static uint8_t *lat[2], *BUF, *MASK;
static long *su;                                   /* sum of u over slice z */
static uint32_t to32(long double p) { long double x = p * 4294967296.0L; if (x < 0) x = 0; if (x > 4294967295.0L) x = 4294967295.0L; x = floorl(x + 0.5L); return (uint32_t)(x > 4294967295.0L ? 4294967295.0L : x); }
static void make_table(tab_t *T, double h) {
    uint8_t b[4][32]; memset(b, 0, sizeof b); int nn = 2 * DIM;
    for (int U = 0; U <= 2 * nn; U += 2) for (int up = 0; up < 2; up++) {
        long double S = U - nn, a = 2.0L * ((long double)beta_ * S + h), pm;       /* pm: probability of s = -1 after the Metropolis step */
        pm = up ? (a <= 0 ? 1.0L : expl(-a)) : (a >= 0 ? 0.0L : 1.0L - expl(a));
        uint32_t t = to32(pm); for (int k = 0; k < 4; k++) b[k][U + up] = b[k][U + up + 16] = (t >> (8 * k)) & 255;
    }
    for (int k = 0; k < 4; k++) _mm256_storeu_si256(&T->t[k], _mm256_loadu_si256((v32 *)b[k]));
}
#define GE(r, t) _mm256_cmpeq_epi8(_mm256_max_epu8(r, t), r)
#define LD(p) _mm256_loadu_si256((const v32 *)(p))
static inline uint8_t *SL(int c, long z) { return lat[c] + z * STR + PAD; }
static inline void halo(uint8_t *A) { memcpy(A + H, A, PAD); memcpy(A - PAD, A + H - PAD, PAD); }

/* out-of-place Metropolis flips of one sublattice of one slice; returns the change of M */
static __attribute__((noinline)) long halfslice(uint8_t *restrict X, const uint8_t *restrict Xold, const uint8_t *y0, const uint8_t *y1, const uint8_t *y2, const uint8_t *y3,
                                                const uint8_t *y4, const uint8_t *y5, const tab_t *T, long n) {
    rng_t r = *RNG;
    const v32 t3 = LD(&T->t[3]), zero = _mm256_setzero_si256(), two = _mm256_set1_epi8(2), one = _mm256_set1_epi8(1);
    v32 acc = zero, aco = zero; const int d3 = DIM == 3;
    for (long i = 0; i < n; i += 32) {
        v32 U = _mm256_add_epi8(_mm256_add_epi8(LD(y0 + i), LD(y1 + i)), _mm256_add_epi8(LD(y4 + i), LD(y5 + i)));
        if (d3) U = _mm256_add_epi8(U, _mm256_add_epi8(LD(y2 + i), LD(y3 + i)));
        v32 xo = LD(Xold + i);
        U = _mm256_add_epi8(U, _mm256_min_epu8(xo, one));
        v32 rr = rnd(&r), a = _mm256_shuffle_epi8(t3, U), g = GE(rr, a), e = _mm256_cmpeq_epi8(rr, a);
        if (__builtin_expect(!_mm256_testz_si256(e, e), 0)) {
            for (int k = 2; k >= 0; k--) {
                rr = rnd(&r); a = _mm256_shuffle_epi8(LD(&T->t[k]), U);
                g = _mm256_blendv_epi8(g, GE(rr, a), e); e = _mm256_and_si256(e, _mm256_cmpeq_epi8(rr, a));
                if (_mm256_testz_si256(e, e)) break;
            }
        }
        v32 x = _mm256_and_si256(g, two);
        if (i + 32 > n) x = _mm256_blendv_epi8(xo, x, LD(MASK));      /* bytes beyond the end of the slice stay as they are */
        _mm256_storeu_si256((v32 *)(X + i), x);
        acc = _mm256_add_epi64(acc, _mm256_sad_epu8(x, zero)); aco = _mm256_add_epi64(aco, _mm256_sad_epu8(xo, zero));
    }
    *RNG = r;
    int64_t t[4]; _mm256_storeu_si256((v32 *)t, _mm256_sub_epi64(acc, aco));
    return (long)(t[0] + t[1] + t[2] + t[3]);
}

static long M, Mlo, Mhi, bw, nb; static double *lnw; static long nacc, nprop; static int FREE = 0;
static void sweep(void) {
    for (int c = 0; c < 2; c++) for (long z = 0; z < Lz; z++) {
        int p = (c + z) & 1; uint8_t *X = SL(c, z); const uint8_t *Y = SL(1 - c, z), *Yd = SL(1 - c, z ? z - 1 : Lz - 1), *Yu = SL(1 - c, z + 1 < Lz ? z + 1 : 0);
        long a = Lx, o0 = p ? 0 : -1, o1 = p ? 1 : 0, o2 = p ? (a + 1) / 2 : (a - 1) / 2, o3 = p ? -(a - 1) / 2 : -(a + 1) / 2;
        if (DIM == 2) o2 = o3 = 0;
        long dm = halfslice(BUF, X, Y + o0, Y + o1, Y + o2, Y + o3, Yd, Yu, TAB, H), M1 = M + dm;
        int ok;
        if (FREE) ok = 1;
        else if (M1 < Mlo || M1 >= Mhi) ok = (M < Mlo && M1 > M) || (M >= Mhi && M1 < M);
        else if (M < Mlo || M >= Mhi) ok = 1;
        else if (!lnw) ok = 1;
        else { double dl = lnw[(M1 - Mlo) / bw] - lnw[(M - Mlo) / bw]; ok = dl >= 0 || urand() < exp(dl); }
        nprop++;
        if (ok) { memcpy(X, BUF, H); halo(X); M = M1; su[z] += dm; nacc++; }
    }
}
#ifdef _WIN32
static double now(void) { LARGE_INTEGER f, t; QueryPerformanceFrequency(&f); QueryPerformanceCounter(&t); return (double)t.QuadPart / f.QuadPart; }
#else
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
#endif
static void check(void) {                           /* recompute all sums */
    long tot = 0; for (long z = 0; z < Lz; z++) { long s = 0; for (int c = 0; c < 2; c++) { uint8_t *X = SL(c, z); for (long k = 0; k < H; k++) s += X[k]; } if (s != su[z]) { fprintf(stderr, "sum error slice %ld: %ld %ld\n", z, s, su[z]); exit(9); } tot += s; }
    if (tot - V != M) { fprintf(stderr, "M error\n"); exit(9); }
}
static double energy(void) {                        /* sum over bonds s s' */
    double e = 0;
    for (long z = 0; z < Lz; z++) { int c = 0, p = (c + z) & 1; const uint8_t *X = SL(c, z), *Y = SL(1, z), *Yd = SL(1, z ? z - 1 : Lz - 1), *Yu = SL(1, z + 1 < Lz ? z + 1 : 0);
        long a = Lx, o0 = p ? 0 : -1, o1 = p ? 1 : 0, o2 = p ? (a + 1) / 2 : (a - 1) / 2, o3 = p ? -(a - 1) / 2 : -(a + 1) / 2;
        for (long k = 0; k < H; k++) { int S = Y[k + o0] + Y[k + o1] + Yd[k] + Yu[k] - 4; if (DIM == 3) S += Y[k + o2] + Y[k + o3] - 2; e += (X[k] - 1) * S; } }
    return e;
}

/* d = 2: does a cluster of spins u (0: minus, 2: plus) wind around the x direction?  (breadth-first search with the unwrapped x coordinate) */
static int winds(int u) {
    static int *off = NULL, *st = NULL; static uint8_t *cf = NULL; const long n = Lx * Lz; const int NOV = 1 << 30;
    if (!off) { off = malloc(sizeof(int) * n); st = malloc(sizeof(int) * n); cf = malloc(n); }
    for (long z = 0; z < Lz; z++) for (long x = 0; x < Lx; x++) { int p = x & 1, c = (p + z) & 1; cf[z * Lx + x] = SL(c, z)[(x - p) / 2]; off[z * Lx + x] = NOV; }
    for (long i = 0; i < n; i++) if (cf[i] == u && off[i] == NOV) {
        long top = 0; st[top++] = (int)i; off[i] = (int)(i % Lx);
        while (top) { long j = st[--top], x = j % Lx, z = j / Lx; int o = off[j];
            for (int d = 0; d < 4; d++) { long x2 = x, z2 = z; int o2 = o; if (d == 0) { x2 = x + 1 < Lx ? x + 1 : 0; o2++; } else if (d == 1) { x2 = x ? x - 1 : Lx - 1; o2--; } else if (d == 2) z2 = z + 1 < Lz ? z + 1 : 0; else z2 = z ? z - 1 : Lz - 1;
                long k = z2 * Lx + x2; if (cf[k] != u) continue; if (off[k] == NOV) { off[k] = o2; st[top++] = (int)k; } else if (off[k] != o2) return 1; } }
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 14) { fprintf(stderr, "usage: wall slab|pure out dim beta h Lx Ly Lz Mlo Mhi bw tmax seed [nrec twl m0 nblk]\n"); return 2; }
    int slab = !strcmp(argv[1], "slab"); const char *out = argv[2]; DIM = atoi(argv[3]); beta_ = atof(argv[4]); hf = atof(argv[5]);
    Lx = atol(argv[6]); Ly = atol(argv[7]); Lz = atol(argv[8]); Mlo = atol(argv[9]); Mhi = atol(argv[10]); bw = atol(argv[11]); double tmax = atof(argv[12]); uint64_t seed = strtoull(argv[13], 0, 10);
    long nrec = argc > 14 ? atol(argv[14]) : 50; double twl = argc > 15 ? atof(argv[15]) : 30, m0 = argc > 16 ? atof(argv[16]) : 0.45; int nblk = argc > 17 ? atoi(argv[17]) : 32;
    if (DIM == 2) Ly = 1;
    b_ = Lx * Ly; V = b_ * Lz; H = b_ / 2;
    if (b_ % 2 || Lz % 2 || (DIM == 3 && !(Lx & 1))) { fprintf(stderr, "bad geometry\n"); return 2; }
    PAD = ((Lx + 1) / 2 + 31) / 32 * 32; if (DIM == 2) PAD = 1; if (PAD > H) PAD = (Lx + 1) / 2 + 1; if (PAD > H) { fprintf(stderr, "bad PAD\n"); return 2; }
    STR = ((H + 2 * PAD + 31) / 32 + 2) * 32;
    RNG = _mm_malloc(sizeof(rng_t), 64); rng_seed(RNG, seed); TAB = _mm_malloc(sizeof(tab_t), 64); BUF = _mm_malloc(H + 96, 64); MASK = _mm_malloc(32, 32);
    for (int i = 0; i < 32; i++) MASK[i] = i < H % 32 ? 255 : 0;
    for (int c = 0; c < 2; c++) { lat[c] = _mm_malloc(Lz * STR + 128, 64); memset(lat[c], 0, Lz * STR + 128); }
    su = calloc(Lz, sizeof(long)); make_table(TAB, hf);
    Mhi = Mlo + (Mhi - Mlo) / bw * bw; nb = (Mhi - Mlo) / bw;
    /* start: slab of reversed spins, M in the middle of the range */
    double lst = slab ? (Lz - 0.5 * (Mlo + Mhi) / (m0 * b_)) / 2 : 0; M = 0;
    for (long z = 0; z < Lz; z++) { su[z] = 0; for (int c = 0; c < 2; c++) { uint8_t *X = SL(c, z); for (long k = 0; k < H; k++) { int u = z < lst ? 0 : 2; if (urand() < 0.5 * (1 - m0)) u = 2 - u; X[k] = u; su[z] += u; } halo(X); } M += su[z]; }
    M -= V;
    FREE = 1; for (int i = 0; i < 40; i++) sweep(); FREE = 0;
    check();
    char fn[2048]; double t0 = now(), el; long nsw = 0;
    if (slab) {
        const int NC = nb < 64 ? nb : 64; double *cw = calloc(NC, sizeof(double)); lnw = calloc(nb, sizeof(double)); double t = t0, f = 2e-3; long tt = 0;
        while (t - t0 < twl) {
            for (int i = 0; i < 64; i++) { sweep(); tt++; if (M >= Mlo && M < Mhi) { long k = (M - Mlo) / bw; int q = (int)(k * NC / nb); f = (double)NC / tt < 2e-3 ? (double)NC / tt : 2e-3; cw[q] -= f;
                    long k0 = (q * nb + NC - 1) / NC, k1 = ((q + 1) * nb + NC - 1) / NC; for (long j = k0; j < k1 && j < nb; j++) lnw[j] = cw[q]; } }
            t = now();
        }
        for (long j = 0; j < nb; j++) { double x = (j + 0.5) * NC / nb - 0.5; int q = (int)floor(x); if (q < 0) q = 0; if (q > NC - 2) q = NC - 2; lnw[j] = cw[q] + (x - q) * (cw[q + 1] - cw[q]); }
        fprintf(stderr, "WL done: %ld sweeps, f %.2e, range of lnW %.3f, acc %.4f\n", tt, f, cw[0] - cw[NC - 1], (double)nacc / nprop);
        double *hist = calloc((size_t)nblk * nb, sizeof(double)), *hs = calloc((size_t)nblk * nb, sizeof(double)), *hr = calloc((size_t)nblk * nb, sizeof(double)); int16_t *rec = malloc(sizeof(int16_t) * Lz);
        snprintf(fn, sizeof fn, "%s.rec", out); FILE *fr = fopen(fn, "wb"); if (!fr) { perror(fn); return 5; } setvbuf(fr, 0, _IOFBF, 1 << 20);
        double t1 = now(); nacc = nprop = 0; long nr = 0;
        while ((t = now()) - t0 < tmax) {
            int bl = (int)(nblk * (t - t1) / (tmax - (t1 - t0))); if (bl >= nblk) bl = nblk - 1;
            for (long i = 0; i < nrec; i++) { sweep(); nsw++; if (M >= Mlo && M < Mhi) hist[bl * nb + (M - Mlo) / bw]++; }
            for (long z = 0; z < Lz; z++) rec[z] = (int16_t)(su[z] - b_); if (DIM == 3) fwrite(rec, sizeof(int16_t), Lz, fr); nr++;
            if (DIM == 2 && M >= Mlo && M < Mhi) { long k = bl * nb + (M - Mlo) / bw; hr[k]++; if (winds(0) && winds(2)) hs[k]++; }
        }
        fclose(fr); check(); el = now() - t1;
        snprintf(fn, sizeof fn, "%s.dat", out); FILE *fo = fopen(fn, "w");
        fprintf(fo, "{\"mode\":\"slab\",\"dim\":%d,\"beta\":%.10g,\"h\":%.10g,\"Lx\":%ld,\"Ly\":%ld,\"Lz\":%ld,\"V\":%ld,\"Mlo\":%ld,\"bw\":%ld,\"nb\":%ld,\"nblk\":%d,\"nrec\":%ld,\"records\":%ld,\"sweeps\":%ld,\"seed\":%llu,\"acc\":%.5f,\"seconds\":%.1f,\"ns\":%.4f}\n",
                DIM, beta_, hf, Lx, Ly, Lz, V, Mlo, bw, nb, nblk, nrec, nr, nsw, (unsigned long long)seed, (double)nacc / nprop, el, el * 1e9 / ((double)nsw * V));
        for (long j = 0; j < nb; j++) { fprintf(fo, "%.8f", lnw[j]); for (int q = 0; q < nblk; q++) fprintf(fo, " %.0f", hist[q * nb + j]); fprintf(fo, "\n"); }
        fclose(fo);
        if (DIM == 2) { snprintf(fn, sizeof fn, "%s.wnd", out); fo = fopen(fn, "w"); for (long j = 0; j < nb; j++) { for (int q = 0; q < nblk; q++) fprintf(fo, "%.0f %.0f ", hr[q * nb + j], hs[q * nb + j]); fprintf(fo, "\n"); } fclose(fo); }
    } else {
        const long nr = Lz / 2 + 1, nq = 6 + 3 * nr; double *A = calloc(nblk * nq, sizeof(double)), t, t1; double *S = malloc(sizeof(double) * Lz), *C = malloc(sizeof(double) * nr);
        if (Mhi <= Mlo) Mhi = V + 1;
        lnw = NULL; while (now() - t0 < twl) for (int i = 0; i < 64; i++) sweep();
        t1 = now();
        while ((t = now()) - t0 < tmax) {
            int bl = (int)(nblk * (t - t1) / (tmax - (t1 - t0))); if (bl >= nblk) bl = nblk - 1; double *a = A + bl * nq;
            for (int q = 0; q < 16; q++) {
                for (long i = 0; i < nrec; i++) { sweep(); nsw++; }
                double Md = (double)M / b_, mz = m0;                       /* slices per site, shifted by m0 */
                for (long z = 0; z < Lz; z++) S[z] = (double)(su[z] - b_) / b_ - mz;
                double x = Md - mz * Lz; (void)Md;
                for (long r = 0; r < nr; r++) { double s = 0; for (long z = 0; z + r < Lz; z++) s += S[z] * S[z + r]; for (long z = Lz - r; z < Lz; z++) s += S[z] * S[z + r - Lz]; C[r] = s / Lz; }
                a[0]++; a[1] += x; a[2] += x * x; a[3] += x * x * x; a[4] += x * x * x * x; if (q == 0) a[5] += 16 * energy();
                for (long r = 0; r < nr; r++) { a[6 + r] += C[r]; a[6 + nr + r] += C[r] * x; a[6 + 2 * nr + r] += C[r] * x * x; }
            }
        }
        check(); el = now() - t1;
        snprintf(fn, sizeof fn, "%s.dat", out); FILE *fo = fopen(fn, "w");
        fprintf(fo, "{\"mode\":\"pure\",\"dim\":%d,\"beta\":%.10g,\"h\":%.10g,\"Lx\":%ld,\"Ly\":%ld,\"Lz\":%ld,\"V\":%ld,\"nblk\":%d,\"nrec\":%ld,\"nr\":%ld,\"sweeps\":%ld,\"seed\":%llu,\"m0\":%.12g,\"seconds\":%.1f,\"ns\":%.4f}\n",
                DIM, beta_, hf, Lx, Ly, Lz, V, nblk, nrec, nr, nsw, (unsigned long long)seed, m0, el, el * 1e9 / ((double)nsw * V));
        for (int q = 0; q < nblk; q++) { for (long j = 0; j < nq; j++) fprintf(fo, "%.15g ", A[q * nq + j]); fprintf(fo, "\n"); }
        fclose(fo);
    }
    fprintf(stderr, "%s: %ld sweeps, %.1f s, %.3f ns per site and sweep, acc %.4f\n", out, nsw, el, el * 1e9 / ((double)nsw * V), (double)nacc / (nprop ? nprop : 1));
    return 0;
}
