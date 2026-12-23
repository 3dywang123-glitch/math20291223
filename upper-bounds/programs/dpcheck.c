/* dpcheck.c -- heuristic minimisation of T + N(A+B) over height sequences of N points; the result must never fall
   below the lower bound used in barrier.py.   usage: dpcheck N seed iters */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64; static u64 rs; static u64 rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; } static double ru(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }
static int N; static double h[64];
static int abv(int i, int k, int j){ return (h[k]-h[i])*(j-i) > (h[j]-h[i])*(k-i); }
static int cost(int *T, int *AB){ *T = 0; *AB = 0; for (int i = 0; i < N; i++) for (int j = i+2; j < N; j++){ int up = 0, m[64]; for (int k = i+1; k < j; k++) up += (m[k] = abv(i,k,j)); if (up == 0 || up == j-i-1) ++*AB;
    for (int k = i+1; k < j; k++){ int ok = 1; for (int l = i+1; l < j && ok; l++) if (l != k && m[l] == m[k]){ int a = l < k ? abv(i,l,k) : abv(k,l,j); if (a != m[k]) ok = 0; } *T += ok; } } return *T + N * *AB; }
int main(int c, char **v){ N = atoi(v[1]); rs = strtoull(v[2],0,10)*0x9E3779B97F4A7C15ULL+7; for (int i = 0; i < 20; i++) rnd(); long it = atol(v[3]); int best = 1<<30, bT = 0, bA = 0;
  for (int rep = 0; rep < 8; rep++){ int T, A; for (int i = 0; i < N; i++) h[i] = ru() + ((i&1) ? 1.5 : 0); int cur = cost(&T,&A);
    for (long k = 0; k < it; k++){ double tp = 6*pow(0.05,(double)k/it); int i = (int)(rnd()%N); double o = h[i]; double r = ru(); if (r < .5) h[i] += (ru()-.5)*pow(10,-3*ru()); else if (r < .8) h[i] = ru()*3; else h[i] = h[rnd()%N]+(ru()-.5)*1e-2;
      int n = cost(&T,&A); if (n <= cur || ru() < exp((cur-n)/tp)){ cur = n; if (n < best){ best = n; bT = T; bA = A; } } else h[i] = o; } }
  printf("%d %d %d %d\n", N, best, bT, bA); return 0; }
