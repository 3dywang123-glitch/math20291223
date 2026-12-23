/* thin.c -- first variation of the number of empty triangles under deleting / adding points.
   For every point z of a perturbed lattice piece:  deg(z) = empty triangles with vertex z,
   I1(z) = triangles whose only interior point is z.  Deleting z changes X3 by  I1(z) - deg(z),
   and lowers X3/n^2 to first order iff  deg(z) - I1(z) > 2 X3 / n.
   usage: thin m design seed [vacancy pattern]      design: horton | merged
   Exact combinatorial orientation (lattice determinant, then heights, then horizontal shifts).            */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <immintrin.h>
#include <omp.h>
typedef long long i64; typedef unsigned long long u64;
static u64 rs; static u64 rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }
static int n; static int *X, *Y; static i64 *H, *G;
static short *B; static int *S; static int bad = 0;
static int orient(int i, int j, int k){
  i64 d = (i64)(X[j]-X[i])*(Y[k]-Y[i]) - (i64)(X[k]-X[i])*(Y[j]-Y[i]); if (d) return d > 0 ? 1 : -1;
  d = (i64)(X[j]-X[i])*(H[k]-H[i]) - (i64)(X[k]-X[i])*(H[j]-H[i]); if (d) return d > 0 ? 1 : -1;
  d = (G[j]-G[i])*(Y[k]-Y[i]) - (G[k]-G[i])*(Y[j]-Y[i]); if (d) return d > 0 ? 1 : -1;
  bad = 1; return 0; }
static __declspec(thread) int TI;
static int cmpang(const void *a, const void *b){ return -orient(TI, *(const int*)a, *(const int*)b); }
static int sgn_[2][12][4096];
static i64 height(int x, int des, int f, int L){ i64 h = 0;
  if (des == 0) for (int l = 0; l < L; l++) h = h*512 + (((x>>l)&1) ^ sgn_[f][l][x&((1<<l)-1)] ? 1 : -1);
  else for (int l = 0; l < L; l += 2) h = h*2048 + 2*(((x>>l)&1) ^ sgn_[f][l][x&((1<<l)-1)] ? 1 : -1) + (((x>>(l+1))&1) ^ sgn_[f][l+1][x&((2<<l)-1)] ? 1 : -1);
  return h; }
int main(int argc, char **argv){
  int m = atoi(argv[1]), des = !strcmp(argv[2],"merged"); rs = strtoull(argv[3],0,10)*0x9E3779B97F4A7C15ULL + 99; for (int i = 0; i < 40; i++) rnd();
  int vac = argc > 4 ? atoi(argv[4]) : 0;             /* 0 none; 1 = delete x,y both even; 2 = both = 0 mod 3; 3 = x+y even ... */
  int L = 0; while ((1<<L) < m) L++; if (des && (L&1)) L++;
  for (int f = 0; f < 2; f++) for (int l = 0; l < 12; l++) for (int c = 0; c < 4096; c++) sgn_[f][l][c] = (int)(rnd()&1);
  int N = m*m; X = malloc(N*4); Y = malloc(N*4); H = malloc(N*8); G = malloc(N*8); n = 0;
  for (int x = 0; x < m; x++) for (int y = 0; y < m; y++){
    if (vac == 1 && !(x&1) && !(y&1)) continue; if (vac == 2 && x%3 == 0 && y%3 == 0) continue;
    X[n] = x; Y[n] = y; H[n] = height(x,des,0,L); G[n] = height(y,des,1,L); n++; }
  B = malloc((size_t)n*n*2); S = malloc((size_t)n*n*4);
  { int i;
  #pragma omp parallel for schedule(dynamic,16)
  for (i = 0; i < n; i++){ int k = n-i-1; int *o = malloc((k+1)*4), *rk = malloc((n+1)*4), *F = calloc(k+2,4), *Q = calloc(k+2,4);
    for (int j = 0; j < k; j++) o[j] = i+1+j; TI = i; qsort(o,k,4,cmpang); for (int j = 0; j < k; j++) rk[o[j]] = j+1;
    for (int j = i+1; j < n; j++){ int c = 0, s = 0; for (int r = rk[j]; r > 0; r -= r&-r){ c += F[r]; s += Q[r]; }
      B[(size_t)i*n+j] = (short)c; S[(size_t)i*n+j] = s; for (int r = rk[j]; r <= k; r += r&-r){ F[r]++; Q[r] += j; } }
    free(o); free(rk); free(F); free(Q); } }
  if (bad){ printf("degenerate\n"); return 1; }
  i64 X3 = 0, N1 = 0; i64 *deg = calloc(n,8), *I1 = calloc(n,8);
  #pragma omp parallel
  { i64 *dg = calloc(n,8), *i1 = calloc(n,8); i64 x3 = 0, n1 = 0; short *ra = _aligned_malloc((n+64)*2,64), *dc = _aligned_malloc((n+64)*2,64); int *o = malloc((n+1)*4);
    int a;
    #pragma omp for schedule(dynamic,8)
    for (a = 0; a < n; a++){ int k = n-a-1; for (int j = 0; j < k; j++) o[j] = a+1+j; TI = a; qsort(o,k,4,cmpang); for (int j = 0; j < k; j++) ra[o[j]] = (short)j; memset(dc,0,(n+64)*2);
      const short *Ba = B+(size_t)a*n; const int *Sa = S+(size_t)a*n; const __m256i one = _mm256_set1_epi16(1);
      for (int b = a+1; b < n-1; b++){ const short *Bb = B+(size_t)b*n; const int *Sb = S+(size_t)b*n; __m256i rb = _mm256_set1_epi16(ra[b]), bab = _mm256_set1_epi16(Ba[b]); int db = 0; int c = b+1;
        for (; c+16 <= n; c += 16){ __m256i rc = _mm256_loadu_si256((const __m256i*)(ra+c)), bac = _mm256_loadu_si256((const __m256i*)(Ba+c)), bbc = _mm256_loadu_si256((const __m256i*)(Bb+c));
          __m256i up = _mm256_cmpgt_epi16(rc, rb);                      /* b below ac */
          __m256i i_ = _mm256_sub_epi16(_mm256_add_epi16(bab,bbc), bac);  /* b above ac: interior = i_ ; b below ac: -i_ - 1 */
          __m256i v = _mm256_xor_si256(i_, up);                         /* xor with all ones = -i_-1 */
          __m256i z = _mm256_cmpeq_epi16(v, _mm256_setzero_si256()); int mz = _mm256_movemask_epi8(z);
          if (mz){ db += _mm_popcnt_u32(mz)/2; _mm256_storeu_si256((__m256i*)(dc+c), _mm256_sub_epi16(_mm256_loadu_si256((const __m256i*)(dc+c)), z)); }
          int m1 = _mm256_movemask_epi8(_mm256_cmpeq_epi16(v, one)) & 0x55555555;
          while (m1){ int q = c + (_tzcnt_u32(m1)>>1); m1 &= m1-1; int s = Sa[b]+Sb[q]-Sa[q]; if (ra[q] > ra[b]) s = -s-b; i1[s]++; n1++; } }
        for (; c < n; c++){ int i_ = Ba[b]+Bb[c]-Ba[c]; if (ra[c] > ra[b]) i_ = -i_-1; if (i_ == 0){ db++; dc[c]++; } else if (i_ == 1){ int s = Sa[b]+Sb[c]-Sa[c]; if (ra[c] > ra[b]) s = -s-b; i1[s]++; n1++; } }
        dg[b] += db; dg[a] += db; x3 += db; }
      for (int c = a+1; c < n; c++) dg[c] += dc[c]; }
    #pragma omp critical
    { for (int i = 0; i < n; i++){ deg[i] += dg[i]; I1[i] += i1[i]; } X3 += x3; N1 += n1; } }
  double nn = (double)n*n; printf("m=%d n=%d %s vac=%d seed=%s  X3/n^2=%.6f  N1/n^2=%.6f\n", m, n, argv[2], vac, argv[3], X3/nn, N1/nn);
  /* classes by x mod 4 height rank, and by y */
  double t = 2.0*X3/n; int K = 4;
  for (int byy = 0; byy < 2; byy++){ printf(byy ? "  by y mod 4:" : "  by x mod 4:"); for (int c = 0; c < K; c++){ double d = 0, e = 0; int q = 0; for (int i = 0; i < n; i++) if (((byy ? Y[i] : X[i])&(K-1)) == c){ d += deg[i]; e += I1[i]; q++; }
      i64 h = height(c,des,byy,2); if (q) printf("  [h=%lld] deg %.4f I1 %.4f D %+.4f", h, d/q/n, e/q/n, (d-e)/q/n - t/n); } printf("\n"); }
  { double c4[4][4] = {{0}}; int q[4][4] = {{0}}; for (int i = 0; i < n; i++){ c4[X[i]&3][Y[i]&3] += (double)(deg[i]-I1[i]); q[X[i]&3][Y[i]&3]++; }
    printf("  D by (x mod 4, y mod 4):"); for (int a = 0; a < 4; a++){ printf(" |"); for (int b = 0; b < 4; b++) printf(" %+.3f", q[a][b] ? c4[a][b]/q[a][b]/n - t/n : 0); } printf("\n"); }
  /* spatial profile: central vs border */
  { double d[3] = {0}, w[3] = {0}, dg2[3] = {0}; for (int i = 0; i < n; i++){ int e = X[i]; if (Y[i] < e) e = Y[i]; if (m-1-X[i] < e) e = m-1-X[i]; if (m-1-Y[i] < e) e = m-1-Y[i]; int r = e < m/12 ? 0 : (e < m/4 ? 1 : 2); d[r] += (double)(deg[i]-I1[i]); dg2[r] += (double)deg[i]; w[r]++; }
    printf("  zone border/middle/centre: D %+.4f %+.4f %+.4f   deg %.4f %.4f %.4f\n", d[0]/w[0]/n-t/n, d[1]/w[1]/n-t/n, d[2]/w[2]/n-t/n, dg2[0]/w[0]/n, dg2[1]/w[1]/n, dg2[2]/w[2]/n); }
  return 0; }
