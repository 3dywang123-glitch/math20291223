/* signotope.c -- all abstract order types of N points sorted by x (rank-3 signotopes), and for each of them
     T = number of empty triangles,  A / B = number of pairs i<j, j-i >= 2, that are open up / open down
   (all points between lie below / above the segment ij).  Prints the Pareto-minimal triples (T,A,B).
   chi(i,j,k) = 1 iff j lies above the segment ik.  Axiom: for a<b<c<d the sequence
   chi(abc), chi(abd), chi(acd), chi(bcd) changes sign at most once.
   Every realisable configuration gives a signotope, so minima over signotopes are valid lower bounds.
   usage: signotope N [part parts]                                                                    */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 11
static int N, part = 0, parts = 1; static unsigned char ab[MX][MX][MX];         /* ab[i][j][k]: j above ik, i<j<k */
static long long total = 0, cnt7 = 0;
static unsigned char seen[200][64][64];
static void leaf(void){ total++; int T = 0, A = 0, B = 0;
  for (int i = 0; i < N; i++) for (int j = i+2; j < N; j++){ int up = 0, dn = 0; unsigned um = 0; for (int k = i+1; k < j; k++) if (ab[i][k][j]){ up++; um |= 1u<<k; } else dn++;
    if (!up) A++; if (!dn) B++;
    for (int k = i+1; k < j; k++){ int a = (um>>k)&1, ok = 1;
      for (int l = i+1; l < j && ok; l++){ if (l == k || (int)((um>>l)&1) != a) continue;
        int above = l < k ? ab[i][l][k] : ab[k][l][j]; if (above != a) ok = 0; }            /* l inside: between chord and the edge at k */
      T += ok; } }
  if (T < 200 && A < 64 && B < 64) seen[T][A][B] = 1; }
static void add(int n);
/* choose chi(i,j,n) for all i<j<n, pairs ordered by j then i */
static void rec(int n, int i, int j){
  if (j == n){ if (n == 6){ if ((cnt7++ % parts) != part) return; } add(n+1); return; }
  int ni = i+1, nj = j; if (ni == j){ ni = 0; nj = j+1; }
  for (int s = 0; s < 2; s++){ ab[i][j][n] = (unsigned char)s; int ok = 1;
    /* check quadruples (a,b,c,n) whose three signs with n are now all set: pairs (a,b),(a,c),(b,c); last set is (i,j) = (b,c) */
    for (int a = 0; a < i && ok; a++){ int x1 = ab[a][i][j], x2 = ab[a][i][n], x3 = ab[a][j][n], x4 = s; if ((x1 != x2) + (x2 != x3) + (x3 != x4) > 1) ok = 0; }
    if (ok) rec(n, ni, nj); } }
static void add(int n){ if (n == N){ leaf(); return; } rec(n, 0, 1); }
int main(int argc, char **argv){ N = atoi(argv[1]); if (argc > 3){ part = atoi(argv[2]); parts = atoi(argv[3]); }
  if (N < 3 || N > 10) return 1; if (N <= 6){ if (part) return 0; parts = 1; }
  add(2); printf("N %d count %lld\n", N, total);
  for (int T = 0; T < 200; T++) for (int A = 0; A < 64; A++) for (int B = 0; B < 64; B++) if (seen[T][A][B]){ int dom = 0;
    for (int t = 0; t <= T && !dom; t++) for (int a = 0; a <= A && !dom; a++) for (int b = 0; b <= B && !dom; b++) if (seen[t][a][b] && (t < T || a < A || b < B)) dom = 1;
    if (!dom) printf("P %d %d %d\n", T, A, B); }
  return 0; }
