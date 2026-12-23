/* Small critical droplets in a field h < 0 parallel to the minority phase: flat histogram in the size q of the largest droplet (analysis: small.py).
 *
 * The lattice is divided into blocks (nbl per direction) with the magnetizations M_b.  Clusters of negative blocks are connected through faces.  q is the sum over the largest
 * cluster and all blocks that touch it of (mref v_b - M_b)/2, i.e. half the local deficit of magnetization.  States whose second cluster exceeds n2cut are rejected.
 *
 * Weight exp(-H + h M - g(q)), g piecewise constant on bins of q.  Step: K sweeps of local Metropolis updates (drop.c), each with a random order of the two sublattices;
 * then acceptance min(1, exp(g(q) - g(q'))), q' <= qhi.  The first tad seconds refine g (Wang-Landau); afterwards g is constant.
 *
 * Output <out>.fkh: 4096-byte JSON header; double h_k[nf]; int64 edges[nb+1]; double g[nb]; double sums[nblk][nb][10][5 + nf]: classes of the second cluster in tenths of n2cut;
 *   counts, sum x ... sum x^4 with x = (M - M0)/S0, sum exp((h_k - h)(M - M0)) for the nf target fields h_k.
 *
 * Usage: small out dim beta L h gfile K tad tmax seed a b V        with the environment variables BK_N = nbl, BK_MREF = mref
 *   gfile: 'nb nf M0 S0 n2cut'; nf target fields; nb lines 'edge g'; last edge.   Boxes: helical with V = nz b + r, b = ny a + s, |r|, |s| <= 2.
 * Build: gcc -std=gnu99 -O3 -mavx2 -mbmi2 -mfma -funroll-loops small.c -o small -lm
 */
#define main drop_main
#include "drop.c"
#undef main

static int NBL; static double MREF; static long N2; static uint8_t *SP; static int32_t *bmag, *bvol; static int *bx, *by_, *bz_; static int32_t *lab, *stk;
static void blocks_init(void) {
    SP = _mm_malloc(V + 128, 64); long nb3 = DIM == 3 ? (long)NBL * NBL * NBL : (long)NBL * NBL; bmag = calloc(nb3, 4); bvol = calloc(nb3, 4); lab = calloc(nb3, 4); stk = calloc(nb3 + 8, 4);
    bx = malloc((A_ + 1) * sizeof(int)); for (long x = 0; x < A_; x++) bx[x] = (int)(x * NBL / A_);
    const long ny = DIM == 3 ? (B_ + A_ - 1) / A_ : (V + A_ - 1) / A_, nz = DIM == 3 ? (V + B_ - 1) / B_ : 1; by_ = malloc((ny + 1) * sizeof(int)); bz_ = malloc((nz + 1) * sizeof(int));
    for (long y = 0; y < ny; y++) by_[y] = (int)(y * NBL / ny); for (long z = 0; z < nz; z++) bz_[z] = DIM == 3 ? (int)(z * NBL / nz) : 0;
}
static inline int bid(int x, int y, int z) { return x + NBL * (y + NBL * z); }
/* largest droplet: q (deficit/2); sets N2 (second cluster) */
static __attribute__((noinline)) long droplet(const conf_t *c) {
    const long nb3 = DIM == 3 ? (long)NBL * NBL * NBL : (long)NBL * NBL;
    for (long k = 0; k < H; k += 32) { v32 e = LD(c->E + k), o = LD(c->O + k), lo = _mm256_unpacklo_epi8(e, o), hi = _mm256_unpackhi_epi8(e, o); _mm256_storeu_si256((v32 *)(SP + 2 * k), _mm256_permute2x128_si256(lo, hi, 0x20)); _mm256_storeu_si256((v32 *)(SP + 2 * k + 32), _mm256_permute2x128_si256(lo, hi, 0x31)); }
    memset(bmag, 0, nb3 * 4); static int first = 1; if (first) memset(bvol, 0, nb3 * 4);
    const long Lz = DIM == 3 ? B_ : V;
    for (long n0 = 0, z = 0; n0 < V; n0 += Lz, z++) for (long r0 = 0, y = 0; r0 < Lz && n0 + r0 < V; r0 += A_, y++) {
        const uint8_t *p = SP + n0 + r0; long len = A_; if (r0 + len > Lz) len = Lz - r0; if (n0 + r0 + len > V) len = V - n0 - r0; const int base = NBL * (by_[y] + NBL * bz_[z]);
        for (long x = 0; x < len;) { int b = bx[x]; long x1 = x; int32_t a = 0; while (x1 < len && bx[x1] == b) a += p[x1++]; bmag[base + b] += a; if (first) bvol[base + b] += (int32_t)(x1 - x); x = x1; }
    }
    if (first) first = 0;                                   /* bmag = sum of bytes = M_b + v_b */
    memset(lab, 0, nb3 * 4); int nl = 0, l1 = 0, l2 = 0; long s1 = 0, s22 = 0; const int nz = DIM == 3 ? NBL : 1;
    for (int z = 0; z < nz; z++) for (int y = 0; y < NBL; y++) for (int x = 0; x < NBL; x++) {
        int i0 = bid(x, y, z); if (lab[i0] || bmag[i0] >= bvol[i0]) continue; nl++; long cnt = 0; int sp = 0; stk[sp++] = i0; lab[i0] = nl;
        while (sp) { int i = stk[--sp]; cnt++; int xx = i % NBL, yy = (i / NBL) % NBL, zz = i / (NBL * NBL);
            for (int d = 0; d < 2 * DIM; d++) { int a = xx, b = yy, e = zz, sg = d & 1 ? 1 : NBL - 1; if (d < 2) a = (a + sg) % NBL; else if (d < 4) b = (b + sg) % NBL; else e = (e + sg) % NBL; int j = bid(a, b, e); if (!lab[j] && bmag[j] < bvol[j]) { lab[j] = nl; stk[sp++] = j; } } }
        if (cnt > s1) { s22 = s1; l2 = l1; s1 = cnt; l1 = nl; } else if (cnt > s22) { s22 = cnt; l2 = nl; }
    }
    double q[2] = {0, 0}; if (!l1) { N2 = 0; return 0; }
    for (int which = 0; which < 2; which++) { int l = which ? l2 : l1; if (!l) continue; double a = 0;
        for (int z = 0; z < nz; z++) for (int y = 0; y < NBL; y++) for (int x = 0; x < NBL; x++) { int nbr = 0;
            for (int dz = (DIM == 3 ? -1 : 0); dz <= (DIM == 3 ? 1 : 0) && !nbr; dz++) for (int dy = -1; dy <= 1 && !nbr; dy++) for (int dx = -1; dx <= 1; dx++) if (lab[bid((x + dx + NBL) % NBL, (y + dy + NBL) % NBL, DIM == 3 ? (z + dz + NBL) % NBL : 0)] == l) { nbr = 1; break; }
            if (nbr) { int i = bid(x, y, z); a += 0.5 * ((MREF + 1.0) * bvol[i] - bmag[i]); } }
        q[which] = a; }
    N2 = q[1] > 0 ? (long)q[1] : 0; if (q[1] > q[0]) { double t = q[0]; q[0] = q[1]; q[1] = t; N2 = (long)(q[1] > 0 ? q[1] : 0); }
    return q[0] > 0 ? (long)q[0] : 0;
}
/* one sweep, sublattices in the given order (time-reversed sequence = opposite order) */
static void sweep2(conf_t *c, win_t *w, int first) { for (int t = 0; t < 2; t++) for (long b = 0; b < NB; b++) blk(c, w, first ^ t, b); }

int main(int argc, char **argv) {
    if (argc < 11) { fprintf(stderr, "usage: small out dim beta L h gfile K tad tmax seed [a b V]\n gfile: 'nb nf M0 S0' ; nf fields ; nb lines 'edge g' ; last edge (= nhi + 1)\n"
                                     " environment BK_N: blocks per direction, BK_MREF: reference magnetisation per site;  K sweeps per step; tad: seconds of Wang-Landau refinement\n"); return 2; }
    const char *out = argv[1]; DIM = atoi(argv[2]); beta_ = atof(argv[3]); long L = atol(argv[4]); L_ = L; double h = atof(argv[5]); int K = atoi(argv[7]); double tad = atof(argv[8]), tmax = atof(argv[9]);
    uint64_t seed = strtoull(argv[10], 0, 10);
    if (argc >= 14) { A_ = atol(argv[11]); B_ = atol(argv[12]); V = atol(argv[13]); }
    else if (DIM == 3) { A_ = L + 1 - (L & 1); B_ = A_ * L + 1; if (!(B_ & 1)) B_++; V = 64 * lround((double)B_ * L / 64.0); }
    else { A_ = L + 1 - (L & 1); B_ = 1; V = 64 * lround((double)A_ * L / 64.0); }
    if (!(A_ & 1) || !(B_ & 1) || V % 64) { fprintf(stderr, "bad geometry\n"); return 2; }
    H = V / 2; ap = (A_ - 1) / 2; bp = (B_ - 1) / 2; { long mx = ap > bp ? ap : bp; PAD = ((mx + 1 + 64 + 31) / 32) * 32; }
    long oe[6] = {0, -1, ap, -ap - 1, bp, -bp - 1}, oo[6] = {1, 0, ap + 1, -ap, bp + 1, -bp}; memcpy(offE, oe, sizeof oe); memcpy(offO, oo, sizeof oo);
    RNG = _mm_malloc(sizeof(rng_t), 64); rng_seed(RNG, seed);
    int nb, nf; long n2cut; double M0, S0, hk[16]; FILE *f = fopen(argv[6], "r"); if (!f || fscanf(f, "%d %d %lf %lf %ld", &nb, &nf, &M0, &S0, &n2cut) != 5 || nf > 16) { fprintf(stderr, "bad gfile\n"); return 5; }
    for (int i = 0; i < nf; i++) if (fscanf(f, "%lf", hk + i) != 1) return 5;
    int64_t *ed = malloc((nb + 1) * sizeof *ed); double *g = calloc(nb, sizeof *g);
    for (int i = 0; i < nb; i++) { double a; if (fscanf(f, "%lf %lf", &a, g + i) != 2) return 5; ed[i] = (int64_t)a; } { double a; if (fscanf(f, "%lf", &a) != 1) return 5; ed[nb] = (int64_t)a; } fclose(f);
    const long nhi = ed[nb] - 1; int32_t *bin = malloc((nhi + 2) * sizeof *bin); for (int i = 0; i < nb; i++) for (long n = ed[i]; n < ed[i + 1]; n++) bin[n] = i;
    NBL = getenv("BK_N") ? atoi(getenv("BK_N")) : 0; MREF = getenv("BK_MREF") ? atof(getenv("BK_MREF")) : 0; if (NBL < 3 || MREF <= 0) { fprintf(stderr, "BK_N, BK_MREF\n"); return 2; } blocks_init();
    TMP = newlat(); if (getenv("DROP_BS")) BS = atol(getenv("DROP_BS")); if (BS > H) BS = H; BUF = _mm_malloc(BS + 64, 64); NB = (H + BS - 1) / BS; LAG = 1;
    win_t w; memset(&w, 0, sizeof w); w.K = 1e300; w.hb = h; w.tab = _mm_malloc(sizeof(tab_t), 64); make_table(w.tab, h); RAMP = 1;
    conf_t C, Q; C.E = newlat(); C.O = newlat(); Q.E = newlat(); Q.O = newlat(); C.me = C.mo = 0; const double m0 = M0 / V;
    /* start: + phase; odd seeds with a ball of minus spins of about 60 % of nhi */
    { double vol = (seed & 1) ? 0.6 * nhi / (m0 > 0.3 ? m0 : 0.3) : 0, r2 = DIM == 3 ? pow(vol * 3 / (4 * M_PI), 2.0 / 3) : vol / M_PI;
      for (long n = 0; n < V; n++) { long z = DIM == 3 ? n / B_ : 0, rem = DIM == 3 ? n % B_ : n, y = rem / A_, x = rem % A_; double dx = x - A_ / 2.0, dy = y - L / 2.0, dz = DIM == 3 ? z - L / 2.0 : 0;
        int u = dx * dx + dy * dy + dz * dz < r2 ? 0 : 2; if (urand() < 0.5 * (1 - m0)) u = 2 - u; if (n & 1) { C.O[n >> 1] = u; C.mo += u; } else { C.E[n >> 1] = u; C.me += u; } } halo(C.E); halo(C.O); }
    long n = droplet(&C); for (int i = 0; i < 400 && n > nhi; i++) { for (long k = 0; k < V / 200; k++) { long j = (long)(urand() * V); uint8_t *p = (j & 1) ? C.O + (j >> 1) : C.E + (j >> 1); if (!*p) { *p = 2; if (j & 1) C.mo += 2; else C.me += 2; } } halo(C.E); halo(C.O); n = droplet(&C); }
    if (n > nhi) { fprintf(stderr, "start above nhi\n"); return 6; }
    const long start2 = N2;
    long *vis = calloc(nb, sizeof *vis); const int nblk = 16, ns = 5 + nf; const int NQ = 10; double *S = calloc((size_t)nblk * nb * NQ * ns, sizeof(double)); long cur2 = start2 <= n2cut ? start2 : n2cut; if (getenv("DROP_DEADLINE")) { double d = atof(getenv("DROP_DEADLINE")) - (double)time(0); if (d < tmax) tmax = d; }
    double t0 = now(), tlast = t0, tm = -1; long it = 0, acc = 0, prod = 0, trips = 0; int lastend = 0, done = 0; char fn[2048], fn2[2048]; const long cp = H + 2 * PAD;
    while (!done) {
        double t = now(); int ad = t - t0 < tad; if (!ad && tm < 0) {
            tm = t; acc = prod = trips = 0;                 /* end of the refinement: rarely visited bins at both ends get the weight of their neighbor (no artificial wells) */
            if (tad > 0) { int a = 0, b = nb - 1; while (a < nb - 1 && vis[a] < 30) a++; while (b > a && vis[b] < 30) b--; for (int i = 0; i < a; i++) g[i] = g[a]; for (int i = b + 1; i < nb; i++) g[i] = g[b]; } }
        for (int rep = 0; rep < 8; rep++) {
            memcpy(Q.E - PAD, C.E - PAD, cp); memcpy(Q.O - PAD, C.O - PAD, cp); Q.me = C.me; Q.mo = C.mo;
            for (int k = 0; k < K; k++) sweep2(&C, &w, urand() < 0.5);
            long n1 = droplet(&C); int ok = n1 <= nhi && N2 <= n2cut; if (ok) { double d = g[bin[n]] - g[bin[n1]]; ok = d >= 0 || urand() < exp(d); }
            if (ok) { n = n1; cur2 = N2; acc++; } else { conf_t q = C; C = Q; Q = q; }
            it++; prod++; int b = bin[n];
            if (ad) { double fr = (t - t0) / tad; vis[b]++; g[b] += fr < 0.5 ? 0.05 : 0.05 * pow(0.02, 2 * fr - 1); }
            else {
                int B = (int)(nblk * (t - tm) / (t0 + tmax - tm)); if (B < 0) B = 0; if (B >= nblk) B = nblk - 1; int k2 = (int)(NQ * (double)cur2 / (double)(n2cut + 1)); if (k2 >= NQ) k2 = NQ - 1; double *q = S + (((size_t)B * nb + b) * NQ + k2) * ns, dM = C.me + C.mo - V - M0, x = dM / S0;
                q[0] += 1; q[1] += x; q[2] += x * x; q[3] += x * x * x; q[4] += x * x * x * x; for (int k = 0; k < nf; k++) q[5 + k] += exp((hk[k] - h) * dM);
            }
            if (b >= nb - 2 && lastend != 1) { trips++; lastend = 1; } else if (n <= ed[nb / 8] && lastend != -1) { trips++; lastend = -1; }
        }
        t = now(); done = t - t0 > tmax;
        if ((done || t - tlast > 120) && tm > 0) {
            tlast = t; snprintf(fn, sizeof fn, "%s.tmp", out); snprintf(fn2, sizeof fn2, "%s.fkh", out); FILE *fb = fopen(fn, "wb"); if (!fb) { perror(fn); return 5; }
            static char hdr[4096]; memset(hdr, 32, sizeof hdr); int hl = snprintf(hdr, sizeof hdr, "{\"nq2\":10,\"nbl\":%d,\"mref\":%.10g,\"dim\":%d,\"beta\":%.17g,\"L\":%ld,\"a\":%ld,\"b\":%ld,\"V\":%ld,\"h\":%.17g,\"nb\":%d,\"nf\":%d,\"M0\":%.17g,\"S0\":%.17g,\"nblk\":%d,\"K\":%d,\"n2cut\":%ld,"
                "\"steps\":%ld,\"accept\":%.4f,\"halftrips\":%ld,\"seed\":%llu,\"tad\":%.1f,\"tmax\":%.1f,\"elapsed\":%.1f,\"done\":%d}", NBL, MREF, DIM, beta_, L, A_, B_, V, h, nb, nf, M0, S0, nblk, K, n2cut, prod, (double)acc / prod, trips, (unsigned long long)seed, tad, tmax, t - t0, done);
            hdr[hl] = ' '; hdr[4095] = '\n'; fwrite(hdr, 1, sizeof hdr, fb); fwrite(hk, 8, nf, fb); fwrite(ed, 8, nb + 1, fb); fwrite(g, 8, nb, fb); fwrite(S, 8, (size_t)nblk * nb * NQ * ns, fb); fclose(fb);
#ifdef _WIN32
            remove(fn2);
#endif
            if (rename(fn, fn2)) perror("rename");
        }
    }
    printf("steps %ld accept %.3f half trips %ld elapsed %.1f s ; ns per site and step %.2f (K = %d)\n", prod, (double)acc / prod, trips, now() - t0, (now() - t0) * 1e9 / ((double)it * V), K);
    return 0;
}
