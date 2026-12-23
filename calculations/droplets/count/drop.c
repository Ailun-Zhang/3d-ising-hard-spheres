/* drop.c - umbrella sampling of the magnetisation distribution P_V(M) of the spin-1/2 Ising model (d = 2 or 3).
 *
 *   target weight of window w:  exp( beta sum_<xy> s_x s_y ) * W_w(M),
 *   W_w(M) = exp( hb_w (M - Mc_w) - (M - Mc_w)^2 / (2 K_w) )
 *
 * Geometry: V sites n = 0..V-1 on a ring, neighbors n+-1, n+-a (d=2), n+-1, n+-a, n+-b (d=3), mod V;
 *   a, b odd, V a multiple of 64: a simple cubic (square) lattice on a slightly sheared torus, shortest periods ~ L.
 * Update: all spins of one sublattice get an independent Metropolis flip (METRO=1; or heat bath, METRO=0) at the constant
 *   field hb_w; given the other sublattice they are independent, so this block step is reversible with respect to
 *   exp(-H + hb M); the block is then accepted with min(1, exp(-(M'-Mc)^2/2K + (M-Mc)^2/2K)).  The blocks are pieces of BS sites of one
 *   sublattice, visited in a skewed order, four sweeps per pass through memory; any order that does not depend on the state is valid.
 *   Exact for every K; the proposal is written out of place, so a rejection costs nothing extra.
 * Replica exchange: neighboring windows swap their configurations with the usual Metropolis test (depends on M only).
 * Random numbers: 4 x xoshiro256++ in one AVX2 register, probabilities resolved to 32 bits (byte-sliced comparison).
 *
 * Output: <out>.hst : 4096-byte JSON header, then for each of the nblk time blocks and each window: int32 lo, int32 n,
 *         n x uint32 counts of the bins lo..lo+n-1; bin i holds the magnetisations -V+bw*i <= M < -V+bw*(i+1); every sweep
 *         after the thermalisation is counted.   <out>.log : per window acceptance and swap rates.
 *
 * Build: gcc -std=gnu99 -O3 -mavx2 -mbmi2 -mfma -funroll-loops drop.c -o drop -lm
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

#define VERSION "drop-4.1"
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
static rng_t *RNG;                      /* 32-byte aligned heap memory: no aligned vectors on the Windows stack */
static double ubuf[4];
static int upos = 4;
static double urand(void) {             /* uniform in (0,1) with 52 bits */
    if (upos == 4) {
        uint64_t t[4]; _mm256_storeu_si256((v32 *)t, rnd(RNG));
        for (int i = 0; i < 4; i++) ubuf[i] = ((double)(t[i] >> 12) + 0.5) * (1.0 / 4503599627370496.0);
        upos = 0;
    }
    return ubuf[upos++];
}

/* ---------------------------------------------------------------- lattice */
static int DIM;
static long V, H, A_, B_, ap, bp, PAD, L_;
static long offE[6], offO[6];
static double beta_;
static int METRO = 1;                   /* 1: Metropolis flips, 0: heat bath */

typedef struct { v32 t[4]; } tab_t;     /* byte k (3 = most significant) of the threshold for s = -1, indexed by U */
typedef struct {
    uint8_t *E, *O;                     /* sublattices, value u = s+1 in {0,2}, with halo */
    long me, mo;                        /* sums of the bytes u over E and O; M = me + mo - V */
} conf_t;
typedef struct { double Mc, K, hb; tab_t *tab; long acc, prop, sacc, sprop; } win_t;

static uint32_t to32(long double p) {
    long double x = p * 4294967296.0L;
    if (x < 0) x = 0;
    if (x > 4294967295.0L) x = 4294967295.0L;
    x = floorl(x + 0.5L);
    return (uint32_t)(x > 4294967295.0L ? 4294967295.0L : x);
}
static void make_table(tab_t *T, double h) {
    uint8_t b[4][32];
    memset(b, 0, sizeof b);
    int nn = 2 * DIM;
    for (int U = 0; U <= 2 * nn; U += 2) for (int up = 0; up < 2; up++) {
        long double S = U - nn, a = 2.0L * ((long double)beta_ * S + h), pm;   /* a = ln [w(+)/w(-)] */
        if (METRO) pm = up ? (a <= 0 ? 1.0L : expl(-a)) : (a >= 0 ? 0.0L : 1.0L - expl(a));
        else pm = 1.0L / (1.0L + expl(a));
        uint32_t t = to32(pm);
        for (int k = 0; k < 4; k++) b[k][U + up] = b[k][U + up + 16] = (t >> (8 * k)) & 255;
    }
    for (int k = 0; k < 4; k++) _mm256_storeu_si256(&T->t[k], _mm256_loadu_si256((v32 *)b[k]));
}
static inline void halo(uint8_t *A) {
    if (PAD <= H) { memcpy(A + H, A, PAD); memcpy(A - PAD, A + H - PAD, PAD); }
    else for (long k = 0; k < PAD; k++) { A[H + k] = A[k % H]; A[-1 - k] = A[H - 1 - (k % H)]; }
}
#define GE(r, t) _mm256_cmpeq_epi8(_mm256_max_epu8(r, t), r)
#define LD(p) _mm256_loadu_si256((const v32 *)(p))

/* X <- heat bath given Y; returns the sum of the bytes of X.  (halo of X is not set here) */
static __attribute__((noinline)) long half(uint8_t *restrict X, const uint8_t *restrict Xold, const uint8_t *restrict Y, const long *o, const tab_t *T) {
    rng_t r = *RNG;
    const v32 t3 = LD(&T->t[3]), zero = _mm256_setzero_si256(), two = _mm256_set1_epi8(2), one = _mm256_set1_epi8(1);
    v32 acc = zero;
    const uint8_t *y0 = Y + o[0], *y1 = Y + o[1], *y2 = Y + o[2], *y3 = Y + o[3], *y4 = Y + o[4], *y5 = Y + o[5];
    const int d3 = DIM == 3;
    for (long i = 0; i < H; i += 32) {
        v32 U = _mm256_add_epi8(_mm256_add_epi8(LD(y0 + i), LD(y1 + i)), _mm256_add_epi8(LD(y2 + i), LD(y3 + i)));
        if (d3) U = _mm256_add_epi8(U, _mm256_add_epi8(LD(y4 + i), LD(y5 + i)));
        U = _mm256_add_epi8(U, _mm256_min_epu8(LD(Xold + i), one));
        v32 rr = rnd(&r);
        v32 a = _mm256_shuffle_epi8(t3, U);
        v32 g = GE(rr, a), e = _mm256_cmpeq_epi8(rr, a);
        if (__builtin_expect(!_mm256_testz_si256(e, e), 0)) {
            for (int k = 2; k >= 0; k--) {
                rr = rnd(&r);
                a = _mm256_shuffle_epi8(LD(&T->t[k]), U);
                g = _mm256_blendv_epi8(g, GE(rr, a), e);
                e = _mm256_and_si256(e, _mm256_cmpeq_epi8(rr, a));
                if (_mm256_testz_si256(e, e)) break;
            }
        }
        v32 x = _mm256_and_si256(g, two);
        _mm256_storeu_si256((v32 *)(X + i), x);
        acc = _mm256_add_epi64(acc, _mm256_sad_epu8(x, zero));
    }
    *RNG = r;
    uint64_t t[4]; _mm256_storeu_si256((v32 *)t, acc);
    return (long)(t[0] + t[1] + t[2] + t[3]);
}

static long BS = 8192, NB, LAG = 1;      /* block length in sites of one sublattice, number of blocks, skew */
static uint8_t *BUF;
static __attribute__((noinline)) long halfblk(uint8_t *restrict X, const uint8_t *restrict Xold, const uint8_t *restrict Y, const long *o, const tab_t *T, long n) {
    rng_t r = *RNG;                      /* returns sum(new bytes) - sum(old bytes) */
    const v32 t3 = LD(&T->t[3]), zero = _mm256_setzero_si256(), two = _mm256_set1_epi8(2), one = _mm256_set1_epi8(1);
    v32 acc = zero, aco = zero;
    const uint8_t *y0 = Y + o[0], *y1 = Y + o[1], *y2 = Y + o[2], *y3 = Y + o[3], *y4 = Y + o[4], *y5 = Y + o[5];
    const int d3 = DIM == 3;
    for (long i = 0; i < n; i += 32) {
        v32 U = _mm256_add_epi8(_mm256_add_epi8(LD(y0 + i), LD(y1 + i)), _mm256_add_epi8(LD(y2 + i), LD(y3 + i)));
        if (d3) U = _mm256_add_epi8(U, _mm256_add_epi8(LD(y4 + i), LD(y5 + i)));
        v32 xo = LD(Xold + i);
        U = _mm256_add_epi8(U, _mm256_min_epu8(xo, one));
        v32 rr = rnd(&r);
        v32 a = _mm256_shuffle_epi8(t3, U);
        v32 g = GE(rr, a), e = _mm256_cmpeq_epi8(rr, a);
        if (__builtin_expect(!_mm256_testz_si256(e, e), 0)) {
            for (int k = 2; k >= 0; k--) {
                rr = rnd(&r);
                a = _mm256_shuffle_epi8(LD(&T->t[k]), U);
                g = _mm256_blendv_epi8(g, GE(rr, a), e);
                e = _mm256_and_si256(e, _mm256_cmpeq_epi8(rr, a));
                if (_mm256_testz_si256(e, e)) break;
            }
        }
        v32 x = _mm256_and_si256(g, two);
        _mm256_storeu_si256((v32 *)(X + i), x);
        acc = _mm256_add_epi64(acc, _mm256_sad_epu8(x, zero));
        aco = _mm256_add_epi64(aco, _mm256_sad_epu8(xo, zero));
    }
    *RNG = r;
    int64_t t[4]; _mm256_storeu_si256((v32 *)t, _mm256_sub_epi64(acc, aco));
    return (long)(t[0] + t[1] + t[2] + t[3]);
}

static uint8_t *TMP;                    /* spare sublattice */
static int RAMP = 1;                    /* first sweeps from the artificial start: every block is accepted */
static inline __attribute__((unused)) void update(conf_t *c, win_t *w, int odd) {
    long mnew, M = c->me + c->mo - V, M1;
    if (!odd) { mnew = half(TMP, c->E, c->O, offE, w->tab); M1 = mnew + c->mo - V; }
    else      { mnew = half(TMP, c->O, c->E, offO, w->tab); M1 = c->me + mnew - V; }
    double x0 = M - w->Mc, x1 = M1 - w->Mc;
    double dl = (x0 * x0 - x1 * x1) / (2 * w->K);
    w->prop++;
    if (RAMP || dl >= 0 || urand() < exp(dl)) {
        halo(TMP);
        if (!odd) { uint8_t *t = c->E; c->E = TMP; TMP = t; c->me = mnew; }
        else      { uint8_t *t = c->O; c->O = TMP; TMP = t; c->mo = mnew; }
        w->acc++;
    }
}
static inline void blk(conf_t *c, win_t *w, int odd, long b) {
    const long i0 = b * BS, n = i0 + BS <= H ? BS : H - i0;
    uint8_t *X = odd ? c->O : c->E; const uint8_t *Y = odd ? c->E : c->O;
    long dm = halfblk(BUF, X + i0, Y + i0, odd ? offO : offE, w->tab, n);
    double x0 = c->me + c->mo - V - w->Mc, x1 = x0 + dm;
    double dl = (x0 * x0 - x1 * x1) / (2 * w->K);
    w->prop++;
    if (RAMP || dl >= 0 || urand() < exp(dl)) {
        memcpy(X + i0, BUF, n);
        if (odd) c->mo += dm; else c->me += dm;
        w->acc++;
        if (PAD > H) halo(X);
        else {
            if (i0 < PAD) memcpy(X + H + i0, X + i0, (i0 + n < PAD ? i0 + n : PAD) - i0);
            if (i0 + n > H - PAD) { long j = i0 > H - PAD ? i0 : H - PAD; memcpy(X + j - H, X + j, i0 + n - j); }
        }
    }
}
#define TLEV 4
/* TLEV sweeps in one skewed pass; hh (if not NULL) receives M about once per sweep */
static void pass(conf_t *c, win_t *w, uint32_t *hh, long bw) {
    const long K = NB + (TLEV - 1) * LAG; long nxt = 0;
    for (long k = 0; k < K; k++) {
        for (int t = 0; t < TLEV; t++) { long b = k - t * LAG; if (b >= 0 && b < NB) { blk(c, w, 0, b); blk(c, w, 1, b); } }
        if (hh && (k + 1) * TLEV >= (nxt + 1) * K) { hh[(c->me + c->mo) / bw]++; nxt++; }
    }
}
static double lnW(const win_t *w, double M) { double x = M - w->Mc; return w->hb * x - x * x / (2 * w->K); }

#ifdef _WIN32
static double now(void) { LARGE_INTEGER f, t; QueryPerformanceFrequency(&f); QueryPerformanceCounter(&t); return (double)t.QuadPart / f.QuadPart; }
#else
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
#endif
static uint8_t *newlat(void) {
    uint8_t *p = _mm_malloc(H + 2 * PAD + 64, 4096); if (!p) exit(4);
    memset(p, 2, H + 2 * PAD + 64); return p + PAD;
}

int main(int argc, char **argv) {
    if (argc < 11) {
        fprintf(stderr, "usage: drop out dim beta L winfile bw nsweep_per_swap ntherm_iter tmax seed [xstart [a b V]]\n"
                        " winfile: lines 'Mc K hb'; bw = histogram bin width (even); windows with Mc > xstart start without a droplet;\n"
                        " environment: DROP_HEATBATH, DROP_DEADLINE (unix time)\n");
        return 2;
    }
    const char *out = argv[1]; DIM = atoi(argv[2]); beta_ = atof(argv[3]); long L = atol(argv[4]); L_ = L;
    long bw = atol(argv[6]); int nms = atoi(argv[7]); long nth = atol(argv[8]); double tmax = atof(argv[9]);
    uint64_t seed = strtoull(argv[10], 0, 10);
    if (getenv("DROP_HEATBATH")) METRO = 0;
    double xstart = argc >= 12 ? atof(argv[11]) : 1e300;
    if (argc >= 15) { A_ = atol(argv[12]); B_ = atol(argv[13]); V = atol(argv[14]); }
    else if (DIM == 3) { A_ = L + 1 - (L & 1); B_ = A_ * L + 1; if (!(B_ & 1)) B_++; V = 64 * lround((double)B_ * L / 64.0); }
    else { A_ = L + 1 - (L & 1); B_ = 1; V = 64 * lround((double)A_ * L / 64.0); }
    if (!(A_ & 1) || !(B_ & 1) || V % 64) { fprintf(stderr, "bad geometry\n"); return 2; }
    H = V / 2; ap = (A_ - 1) / 2; bp = (B_ - 1) / 2; { long mx = ap > bp ? ap : bp; PAD = ((mx + 1 + 64 + 31) / 32) * 32; }
    long oe[6] = {0, -1, ap, -ap - 1, bp, -bp - 1}, oo[6] = {1, 0, ap + 1, -ap, bp + 1, -bp};
    memcpy(offE, oe, sizeof oe); memcpy(offO, oo, sizeof oo);
    RNG = _mm_malloc(sizeof(rng_t), 64); rng_seed(RNG, seed);

    static win_t W[512]; static conf_t C[512]; int nw = 0;
    FILE *fw = fopen(argv[5], "r"); if (!fw) { perror(argv[5]); return 5; }
    { double a, b, c; while (nw < 512 && fscanf(fw, "%lf %lf %lf", &a, &b, &c) == 3) { W[nw].Mc = a; W[nw].K = b; W[nw].hb = c; nw++; } }
    fclose(fw);
    TMP = newlat();
    if (getenv("DROP_BS")) BS = atol(getenv("DROP_BS"));
    if (BS > H) BS = H;
    BUF = _mm_malloc(BS + 64, 64); NB = (H + BS - 1) / BS; LAG = ((bp > ap ? bp : ap) + 1 + BS - 1) / BS; if (LAG < 1) LAG = 1; if (LAG > NB) LAG = NB;
    for (int i = 0; i < nw; i++) {
        W[i].tab = _mm_malloc(sizeof(tab_t), 64); make_table(W[i].tab, W[i].hb);
        W[i].acc = W[i].prop = W[i].sacc = W[i].sprop = 0;
        C[i].E = newlat(); C[i].O = newlat();
        /* start: a compact block of minus spins (ball in lattice coordinates) with about the wanted deficit */
        C[i].me = C[i].mo = 0;
    }
    char fn[2048], fn2[2048];
    if (bw < 2 || bw % 2) { fprintf(stderr, "bad bw\n"); return 2; }
    double deadline = getenv("DROP_DEADLINE") ? atof(getenv("DROP_DEADLINE")) : 0;
    /* starting configurations: ball of radius r such that M ~ Mc for a unit background m ~ given by window 0 center */
    double m0 = W[0].Mc / V; if (m0 > 0.98) m0 = 0.98; if (m0 < 0.3) m0 = 0.3;
    for (int i = 0; i < nw; i++) {
        double def = (m0 * V - W[i].Mc) / (2 * m0); if (def < 0 || W[i].Mc > xstart) def = 0;   /* number of sites to be reversed */
        double r2 = DIM == 3 ? pow(def * 3 / (4 * M_PI), 2.0 / 3) : def / M_PI;
        for (long n = 0; n < V; n++) {
            long z = DIM == 3 ? n / B_ : 0, rem = DIM == 3 ? n % B_ : n; long y = rem / A_, x = rem % A_;
            double dx = x - A_ / 2.0, dy = y - L / 2.0, dz = DIM == 3 ? z - L / 2.0 : 0;
            int u = (def > 0 && dx * dx + dy * dy + dz * dz < r2) ? 0 : 2;
            if (u && urand() < 0.5 * (1 - m0)) u = 0; else if (!u && urand() < 0.5 * (1 - m0)) u = 2;
            if (n & 1) C[i].O[n >> 1] = u; else C[i].E[n >> 1] = u;
            if (n & 1) C[i].mo += u; else C[i].me += u;
        }
        halo(C[i].E); halo(C[i].O);
    }
    const int nblk = 4; const long nbin = 2 * V / bw + 1;
    uint32_t *hist = calloc((size_t)nblk * nw * nbin, sizeof(uint32_t)); if (!hist) return 4;
    { tab_t *z = _mm_malloc(sizeof(tab_t), 64); make_table(z, 0.0);            /* relax the artificial start at zero field */
      for (int i = 0; i < nw; i++) { tab_t *q = W[i].tab; W[i].tab = z; for (int s = 0; s < 24; s += TLEV) pass(&C[i], &W[i], NULL, bw); W[i].tab = q; } }
    RAMP = 0;
    for (int i = 0; i < nw; i++) W[i].acc = W[i].prop = 0;
    if (deadline > 0 && deadline - (double)time(0) < tmax) tmax = deadline - (double)time(0);
    double t0 = now(), tlast = t0, tmeas = 0; long it = 0, nswp = 0; int done = 0;
    while (!done) {
        double t = now();
        if (it == nth) tmeas = t;
        int blk = 0;
        if (it >= nth) { blk = (int)(nblk * (t - tmeas) / (t0 + tmax - tmeas)); if (blk < 0) blk = 0; if (blk >= nblk) blk = nblk - 1; }
        for (int i = 0; i < nw; i++) {
            uint32_t *hh = hist + ((size_t)blk * nw + i) * nbin;
            for (int k = 0; k < nms; k += TLEV) pass(&C[i], &W[i], it >= nth ? hh : NULL, bw);   /* index (me+mo)/bw, me+mo = M+V */
        }
        if (it >= nth) nswp += nms;
        for (int par = 0; par < 2; par++)
            for (int i = par; i + 1 < nw; i += 2) {
                double Ma = C[i].me + C[i].mo - V, Mb = C[i + 1].me + C[i + 1].mo - V;
                double d = lnW(&W[i], Mb) + lnW(&W[i + 1], Ma) - lnW(&W[i], Ma) - lnW(&W[i + 1], Mb);
                W[i].sprop++;
                if (d >= 0 || urand() < exp(d)) { conf_t q = C[i]; C[i] = C[i + 1]; C[i + 1] = q; W[i].sacc++; }
            }
        it++;
        t = now();
        done = t - t0 > tmax || (deadline > 0 && (double)time(0) >= deadline);
        if ((done || t - tlast > 120) && it > nth) {
            tlast = t;
            snprintf(fn, sizeof fn, "%s.tmp", out); snprintf(fn2, sizeof fn2, "%s.hst", out);
            FILE *fb = fopen(fn, "wb"); if (!fb) { perror(fn); return 5; }
            static char hdr[4096]; memset(hdr, 32, sizeof hdr);
            int hl = snprintf(hdr, sizeof hdr, "{\"version\":\"%s\",\"dim\":%d,\"beta\":%.17g,\"L\":%ld,\"a\":%ld,\"b\":%ld,\"V\":%ld,\"nw\":%d,\"metro\":%d,"
                              "\"bw\":%ld,\"nbin\":%ld,\"nblk\":%d,\"nms\":%d,\"ntherm\":%ld,\"tmax\":%.1f,\"seed\":%llu,\"sweeps\":%ld,\"done\":%d,\"xstart\":%.6g,\"unix\":%lld}",
                              VERSION, DIM, beta_, L, A_, B_, V, nw, METRO, bw, nbin, nblk, nms, nth, tmax, (unsigned long long)seed, nswp, done, xstart, (long long)time(0));
            hdr[hl] = ' '; hdr[4095] = '\n'; fwrite(hdr, 1, sizeof hdr, fb);
            for (int b = 0; b < nblk; b++) for (int i = 0; i < nw; i++) {
                uint32_t *hh = hist + ((size_t)b * nw + i) * nbin; int32_t lo = 0, hi = (int32_t)nbin - 1, h2[2];
                while (lo < nbin && !hh[lo]) lo++;
                while (hi >= lo && !hh[hi]) hi--;
                h2[0] = lo; h2[1] = hi - lo + 1; fwrite(h2, 4, 2, fb);
                if (h2[1] > 0) fwrite(hh + lo, 4, h2[1], fb);
            }
            fclose(fb);
#ifdef _WIN32
            remove(fn2);
#endif
            if (rename(fn, fn2)) perror("rename");
        }
    }
    snprintf(fn, sizeof fn, "%s.log", out); FILE *fb = fopen(fn, "w");
    double el = now() - t0;
    fprintf(fb, "iterations %ld sweeps %ld elapsed %.2f s ; ns per site and sweep %.4f\n", it, nswp, el, el * 1e9 / ((double)it * nms * nw * V));
    for (int i = 0; i < nw; i++)
        fprintf(fb, "%3d Mc %.1f K %.4g hb %.6g acc %.4f swap %.4f\n", i, W[i].Mc, W[i].K, W[i].hb, (double)W[i].acc / W[i].prop,
                W[i].sprop ? (double)W[i].sacc / W[i].sprop : 0.0);
    fclose(fb);
    return 0;
}
