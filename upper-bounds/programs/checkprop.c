/* checkprop.c -- independent check of the one-line propositions of the paper, for FIXED signs.
   For a random but fixed sign system and v2(a) = r we average over all x mod 2^(r+R), a = 2^r * odd, the polynomial
   U_t(q) L_t(q) (brute force over all chains) and compare with the closed forms E_t of the propositions, exactly.
   usage: checkprop tmax seed [horton [rmax]]                                                                       */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long i64; typedef unsigned long long u64;
#define D 9                                 /* polynomial length */
static u64 smix(u64 z){ z += 0x9E3779B97F4A7C15ULL; z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static u64 SEED; static int HORT = 0;
static int sg(int l, u64 x){ u64 c = x & ((1ULL<<l)-1); int s = SEED ? (int)(smix(SEED ^ smix(c*64+l)) & 1) : 0; return (((x>>l)&1) ^ s) ? -1 : 1; }
/* levels below r are constant along the line and are skipped; base 150 > 2t keeps the tiers lexicographic for t <= 74 and fits 64 bits */
static i64 ht(u64 x, int r, int L){ i64 h = 0; if (HORT){ for (int l = r; l < L; l++) h = h*150 + sg(l,x); return h; } for (int l = r & ~1; l < L; l += 2) h = h*4096 + 2*sg(l,x) + sg(l+1,x); return h; }
static int t; static i64 h[600];
static i64 cr(int i, int j, int k){ return (j-i)*(h[k]-h[i]) - (k-i)*(h[j]-h[i]); }          /* > 0: j below segment ik */
static double P[D]; static int side;       /* side +1: upper chains, -1: lower (heights negated) */
static int inside_ok(int i, int j){ for (int k = i+1; k < j; k++) if (cr(0,k,t) < 0 && cr(i,k,j) > 0) return 0; return 1; }   /* no point above chord 0t and below ij */
static void dfs(int prev, int cur, int nv){                                       /* cur = current vertex, nv = interior vertices so far */
  for (int k = cur+1; k <= t; k++){ if (k < t && cr(0,k,t) >= 0) continue; if (prev >= 0 && cr(prev,cur,k) >= 0) continue; if (cur == 0 && k == t) continue;
    if (!inside_ok(cur,k)) continue; if (k == t){ if (nv < D) P[nv] += 1; } else dfs(cur, k, nv+1); } }
static void chains(double *out){ memset(P,0,sizeof P); P[0] = 1; dfs(-1,0,0); memcpy(out,P,sizeof P); }
static void mul(double *r, const double *a, const double *b){ double c[D] = {0}; for (int i = 0; i < D; i++) for (int j = 0; i+j < D; j++) c[i+j] += a[i]*b[j]; memcpy(r,c,sizeof c); }
static void addw(double *r, const double *a, double w){ for (int i = 0; i < D; i++) r[i] += w*a[i]; }
static void Wmu(int mu, double *r){ memset(r,0,D*sizeof(double)); double N = ldexp(1,mu); r[0] = 1; r[1] = N; r[2] = 2*N-mu-2; r[3] = N-mu-1; }
/* closed forms; type 0 = F (merged, even), 1 = F' (merged, odd), 2 = Horton */
static void E(int ty, int T, double *r){ memset(r,0,D*sizeof(double)); int v = 0; while (!((T>>v)&1)) v++; int z = T>>v;
  if (z == 1){ int s = v; double b[D] = {0}, w[D]; b[0] = ldexp(1,-(s-1)); for (int mu = 1; mu < s; mu++){ int red = mu >= 2 && ((ty == 0 && ((mu-s+1)&1) == 0) || (ty == 1 && ((mu-s)&1) == 0)); Wmu(red ? mu-1 : mu, w); addw(b,w,ldexp(1,-mu)); }
    double q[D] = {1,1}; mul(r,q,b); return; }
  if (v > 0){ if (ty == 2) E(2,T/2,r); else if (ty == 1) E(0,T/2,r); else { E(1,T/2,r); if (T == 6){ double c[D] = {1,0.5}; mul(r,r,c); } } return; }
  int w = 0; while ((2<<w) <= T) w++;
  if (ty != 0){ double u[D] = {1, 2-ldexp(1,1-w), 1-ldexp(1,1-w)}; mul(r,u,u); return; }
  double q1[D] = {1,1}, q2[D], q3[D], q4[D]; mul(q2,q1,q1); mul(q3,q2,q1); mul(q4,q2,q2);
  if (T == 3){ memcpy(r,q2,sizeof q2); return; } if (T == 5){ addw(r,q2,.75); addw(r,q4,.25); return; }
  double u[D] = {1, 2-ldexp(1,2-w), 1-ldexp(1,2-w)}; mul(u,u,u); addw(r,u,.25); addw(r,q3,.5); addw(r, (T%12 == 1 || T%12 == 11) ? q4 : q2, .25); }
int main(int argc, char **argv){ int tmax = atoi(argv[1]); SEED = strtoull(argv[2],0,10); HORT = argc > 3; int rmax = argc > 4 ? atoi(argv[4]) : 3; if (tmax > 74) return 1; int bad = 0, n = 0; double mxe = 0;
  for (int r = 0; r <= rmax; r++) for (t = 2; t <= tmax; t++){ int R = 1; while ((1<<R) <= t) R++; R += 1; int L = r+R; if (!HORT && (L&1)) L++; double S[D] = {0}; i64 cnt = 0;
    for (u64 x = 0; x < (1ULL<<(r+R)); x++) for (u64 a = 1; a < (1ULL<<R); a += 2){ double U[D], Lw[D], Q[D];
      for (int i = 0; i <= t; i++) h[i] = ht((x + ((u64)i*a<<r)) & ((1ULL<<L)-1), r, L); side = 1; chains(U); for (int i = 0; i <= t; i++) h[i] = -h[i]; chains(Lw); mul(Q,U,Lw); addw(S,Q,1); cnt++; }
    double e[D]; E(HORT ? 2 : (r&1), t, e); double err = 0; for (int i = 0; i < D; i++){ double d = fabs(S[i]/cnt - e[i]); if (d > err) err = d; } n++; if (err > mxe) mxe = err; if (err > 1e-12){ bad++; printf("MISMATCH r=%d t=%d:", r, t); for (int i = 0; i < D; i++) printf(" %.5f/%.5f", S[i]/cnt, e[i]); printf("\n"); } }
  printf("%s seed %llu: t=2..%d, v2(a)=0..%d: %d polynomials compared, %d mismatches, max error %.1e\n", HORT ? "Horton" : "merged", SEED, tmax, rmax, n, bad, mxe); return 0; }
