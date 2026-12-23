/* windp.c -- lower bounds for  Phi_N(x,y) = min ( T + x A + y B )  over point sequences with N > W points.
   Only pairs of span <= W-1 are charged; the order types of consecutive W-point windows have to be consistent.
   Dynamic programming: states = signotopes on W-1 points, transitions = signotopes on W points.
   T_{<W} gets weight th/4 (th = 0..4): cost >= x A + y B + (th/4)(T_{<W} + (N-W)(N-W+1)/2) + (1-th/4) g3(N).
   usage: windp W N0 N1     prints, for N0 <= N <= N1 and x,y in {N-1,N,N+1}, DP values 4*(...) for th = 0..4   */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#define MX 11
typedef unsigned long long u64; typedef unsigned int u32;
static int W; static unsigned char ab[MX][MX][MX];
static u64 *keys; static int nk = 0, capk; static int collecting = 1;
static u32 *PRE, *SUF; static unsigned char *CT, *CA, *CB; static size_t nw = 0, capw;
static int n0T[1], st_n; static unsigned char *IT, *IA, *IB;
static u64 key(int off, int n){ u64 k = 0; for (int a = 0; a < n; a++) for (int b = a+1; b < n; b++) for (int c = b+1; c < n; c++) k = 2*k + ab[a+off][b+off][c+off]; return k; }
static int cmpk(const void *a, const void *b){ u64 x = *(const u64*)a, y = *(const u64*)b; return x < y ? -1 : x > y; }
static u32 find(u64 k){ int lo = 0, hi = nk-1; while (lo < hi){ int m = (lo+hi)/2; if (keys[m] < k) lo = m+1; else hi = m; } if (keys[lo] != k){ fprintf(stderr,"key\n"); exit(1); } return (u32)lo; }
static void basecost(int i, int j, int *T, int *A, int *B){ int up = 0, dn = 0; unsigned um = 0; for (int k = i+1; k < j; k++) if (ab[i][k][j]){ up++; um |= 1u<<k; } else dn++;
  if (j-i >= 2){ if (!up) ++*A; if (!dn) ++*B; }
  for (int k = i+1; k < j; k++){ int a = (um>>k)&1, ok = 1; for (int l = i+1; l < j && ok; l++){ if (l == k || (int)((um>>l)&1) != a) continue; int above = l < k ? ab[i][l][k] : ab[k][l][j]; if (above != a) ok = 0; } *T += ok; } }
static int NN;
static void leaf(void){
  if (collecting){ if (nk == capk){ capk *= 2; keys = realloc(keys, capk*8ull); } keys[nk++] = key(0,NN); return; }
  if (nw == capw){ capw += capw/2; PRE = realloc(PRE,capw*4); SUF = realloc(SUF,capw*4); CT = realloc(CT,capw); CA = realloc(CA,capw); CB = realloc(CB,capw); }
  int T = 0, A = 0, B = 0; for (int i = 0; i < W-1; i++) basecost(i,W-1,&T,&A,&B);
  PRE[nw] = find(key(0,W-1)); SUF[nw] = find(key(1,W-1)); CT[nw] = (unsigned char)T; CA[nw] = (unsigned char)A; CB[nw] = (unsigned char)B;
  { u32 p = PRE[nw]; int t = 0, a = 0, b = 0; if (IT[p] == 255){ for (int i = 0; i < W-1; i++) for (int j = i+2; j < W-1; j++) basecost(i,j,&t,&a,&b); IT[p] = (unsigned char)t; IA[p] = (unsigned char)a; IB[p] = (unsigned char)b; } }
  nw++; }
static void add(int n);
static void rec(int n, int i, int j){ if (j == n){ add(n+1); return; } int ni = i+1, nj = j; if (ni == j){ ni = 0; nj = j+1; }
  for (int s = 0; s < 2; s++){ ab[i][j][n] = (unsigned char)s; int ok = 1;
    for (int a = 0; a < i && ok; a++){ int x1 = ab[a][i][j], x2 = ab[a][i][n], x3 = ab[a][j][n]; if ((x1 != x2) + (x2 != x3) + (x3 != s) > 1) ok = 0; }
    if (ok) rec(n, ni, nj); } }
static void add(int n){ if (n == NN){ leaf(); return; } rec(n, 0, 1); }
int main(int argc, char **argv){ W = atoi(argv[1]); int N0 = atoi(argv[2]), N1 = atoi(argv[3]);
  capk = 1<<16; keys = malloc(capk*8ull); NN = W-1; add(2); qsort(keys,nk,8,cmpk); collecting = 0;
  IT = malloc(nk); memset(IT,255,nk); IA = malloc(nk); IB = malloc(nk); capw = 1300000; PRE = malloc(capw*4); SUF = malloc(capw*4); CT = malloc(capw); CA = malloc(capw); CB = malloc(capw);
  NN = W; add(2); fprintf(stderr,"states %d windows %llu\n", nk, (u64)nw);
  int njob = (N1-N0+1)*9; int (*out)[5] = malloc(njob*sizeof *out); int jb;
  #pragma omp parallel for schedule(dynamic,1)
  for (jb = 0; jb < njob; jb++){ int N = N1 - jb/9, x = N-1+(jb%9)/3, y = N-1+(jb%9)%3; int *f = malloc(nk*4), *g = malloc(nk*4);
    if (x < y){ for (int th = 0; th < 5; th++) out[jb][th] = -1; free(f); free(g); continue; }            /* reflection symmetry x <-> y */
    for (int th = 0; th < 5; th++){ for (int s = 0; s < nk; s++) f[s] = th*IT[s] + 4*(x*IA[s] + y*IB[s]);
      for (int n = W; n <= N; n++){ for (int s = 0; s < nk; s++) g[s] = 1<<30; for (size_t w = 0; w < nw; w++){ int c = f[PRE[w]] + th*CT[w] + 4*(x*CA[w] + y*CB[w]); if (c < g[SUF[w]]) g[SUF[w]] = c; } int *t = f; f = g; g = t; }
      int b = 1<<30; for (int s = 0; s < nk; s++) if (f[s] < b) b = f[s]; out[jb][th] = b; } free(f); free(g); }
  for (jb = 0; jb < njob; jb++) if (out[jb][0] >= 0) printf("%d %d %d  %d %d %d %d %d\n", N1-jb/9, N1-jb/9-1+(jb%9)/3, N1-jb/9-1+(jb%9)%3, out[jb][0], out[jb][1], out[jb][2], out[jb][3], out[jb][4]);
  return 0; }
