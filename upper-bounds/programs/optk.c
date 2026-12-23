/* optk.c -- exact expected numbers of empty convex k-gons (k = 3..KMAX), in units of p n^2, p = 3/pi^2,
   for lattice perturbations built from periodic tiers (see opt.c for the model).
   DIM 0: one direction only (line step 1, any period N); DIM 1: tier depends on x mod N, N = 2^m;
   DIM 2: tier on (Z/N)^2.  Classes of a tier are refined by an independent random copy of the same design.

   1-line k-gons  : sum_t P_t[k-2] / t^2,  P_t(q) = E[ U_t(q) L_t(q) ]  (upper / lower chains, q per interior vertex)
   2-line k-gons  : sum over r + r' = k and spans s, s' of  C-(s,r) C+(s',r') W(s,s'),  W = (3m - l)/m^2
   3-line k-gons  : T3 * (1,3,3,1)
   modes: optk eval dim N T heights... | optk anneal dim N T seed iters T0 T1 sigma w3 w4 w5 w6 [heights...]     */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define _USE_MATH_DEFINES
#include <math.h>
typedef unsigned long long u64;
static u64 rs = 88172645463325252ULL;
static u64 rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }
static double ru(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }
static double gauss(void){ double u = ru(), v = ru(); if (u < 1e-300) u = 1e-300; return sqrt(-2*log(u))*cos(2*M_PI*v); }

#define TMAX 1030
#define MAXPAR 1024
#define MAXLINES 8000
#define KR 8                     /* powers q^0..q^(KR-1) */
#define KMAX 9
typedef struct { double c[KR]; } Pol;
typedef struct { int per, grp, coset; int off; } Line;
static Line LI[MAXLINES]; static int nL = 0; static int *IDX; static int nIDX = 0;
static int NG = 0; static double GW[64]; static int GN[64], GUNIT[64], GCOS[64];     /* group = (phase, multiplier) */
static int DIM, N, P, T = 64; static double f[MAXPAR]; static double inv[TMAX+1];

static void pmuladd(Pol *r, const Pol *a, const Pol *b, double w){ for (int i = 0; i < KR; i++) if (a->c[i] != 0) for (int j = 0; i+j < KR; j++) r->c[i+j] += w*a->c[i]*b->c[j]; }
static void paddw(Pol *r, const Pol *a, double w){ for (int i = 0; i < KR; i++) r->c[i] += w*a->c[i]; }
static int gcdi(int a, int b){ while (b){ int t = a%b; a = b; b = t; } return a < 0 ? -a : a; }
static void addline(int per, int grp, int coset, const int *ix){ if (nL >= MAXLINES){ fprintf(stderr,"lines\n"); exit(1); }
  LI[nL].per = per; LI[nL].grp = grp; LI[nL].coset = coset; LI[nL].off = nIDX; memcpy(IDX+nIDX, ix, per*sizeof(int)); nIDX += per; nL++; GN[grp]++; }
static void setup(void){
  static int ix[4096]; IDX = malloc(sizeof(int)*2000000); for (int i = 1; i <= TMAX; i++) inv[i] = 1.0/i;
  if (DIM == 0){ P = N; GW[0] = 1; GUNIT[0] = 1; GCOS[0] = 1; NG = 1;
    for (int x0 = 0; x0 < N; x0++){ for (int i = 0; i < N; i++) ix[i] = (x0+i)%N; addline(N, 0, 0, ix); } return; }
  if (DIM == 1){ P = N; int m = 0; while ((1<<m) < N) m++; if ((1<<m) != N){ fprintf(stderr,"N=2^m\n"); exit(1); }
    for (int j = 0; j < m; j++){ double w = (j == 0 ? 2.0/3 + (1.0/3)/(N-1) : (1.0/3)*pow(2,-j)*N/(N-1.0)); int per = N>>j, nu = 0;
      for (int u = 1; u < per; u += 2) if (per == 2 || u < per/2 || per == 2) nu++;
      for (int u = 1; u < per; u += 2){ if (per > 2 && u > per/2) break;
        GW[NG] = w/nu; GUNIT[NG] = (j == 0); GCOS[NG] = 1<<j; GN[NG] = 0;
        for (int x0 = 0; x0 < N; x0++){ for (int i = 0; i < per; i++) ix[i] = (x0 + ((i*u)<<j)) & (N-1); addline(per, NG, x0 & ((1<<j)-1), ix); }
        NG++; } }
    return; }
  P = N*N; int nu = 0;
  for (int pass = 0; pass < 2; pass++) for (int a = 0; a < N; a++) for (int b = 0; b < N; b++){
    if (gcdi(gcdi(a,b),N) != 1) continue; int na = (N-a)%N, nb = (N-b)%N; if (na < a || (na == a && nb < b)) continue;
    if (pass == 0){ nu++; continue; }
    GW[NG] = 1.0/nu; GUNIT[NG] = 1; GCOS[NG] = N; GN[NG] = 0;
    for (int x = 0; x < N; x++) for (int y = 0; y < N; y++){ int co = (((a*y - b*x)%N)+N)%N;
      for (int i = 0; i < N; i++) ix[i] = ((x+a*i)%N)*N + (y+b*i)%N; addline(N, NG, co, ix); }
    NG++; }
}

/* next-tier (unit phase, symmetrised) data */
static Pol Dn[TMAX+1];          /* chains from a fixed point with span n: coefficient r = number of edges */
static Pol Hn[TMAX+1];          /* same, coefficient = interior vertices (edges-1) */
static Pol Pn[TMAX+1], Rn[TMAX+1]; /* E[U L](t), E[L 1(no point above)] */
static double Pno[TMAX+1];      /* P(no point above) */

/* ---- expected generating function of upper chains from 0 to t through the points above the chord.
        w[0..t] heights, per = period, sameEnds: classes of 0 and t agree (then points of that class are ignored) ---- */
static int SP[TMAX+2], nS; static double SW[TMAX+2]; static int SC[TMAX+2];
static int AP[TMAX+2], nA; static const double *GWt; static int Gper, Gt; static double Gc;
static Pol Gres;
static int edge_ok(int i, int j){                     /* no above-chord point of another class strictly below segment i-j */
  double wi = GWt[i], wj = GWt[j], s = (wj-wi)*inv[j-i]; int hor = ((j-i) % Gper) == 0;
  for (int k = i+1; k < j; k++){ double wk = GWt[k]; if (wk - GWt[0] <= Gc*k) continue;           /* below or on the chord */
    if (hor && (k-i) % Gper == 0) continue; if (wk < wi + s*(k-i)) return 0; }
  return 1; }
static void dfs(int a, double sl, const Pol *acc){      /* a = index into S of current vertex; S[0] = 0, S[nS-1] = t */
  for (int b = a+1; b < nS; b++){
    int i = SP[a], j = SP[b]; double s; Pol nx; int hor = ((j-i) % Gper) == 0;
    if (hor){ if (sl <= 0) continue; s = 0; } else { s = (SW[b]-SW[a])*inv[j-i]; if (s >= sl) continue; }
    if (a == 0 && b == nS-1){ if (!hor) continue; else continue; }                        /* direct edge = trivial chain, added separately */
    if (!edge_ok(i,j)) continue;
    memset(&nx,0,sizeof nx);
    if (hor){ const Pol *H = &Hn[(j-i)/Gper]; int nz = 0; for (int r = 0; r < KR; r++) if (H->c[r] != 0) nz = 1; if (!nz) continue; pmuladd(&nx, acc, H, 1); }
    else nx = *acc;
    if (b == nS-1){ paddw(&Gres, &nx, 1); continue; }
    Pol sh; memset(&sh,0,sizeof sh); for (int r = 1; r < KR; r++) sh.c[r] = nx.c[r-1];     /* vertex j */
    dfs(b, s, &sh);
  } }
static double pl[TMAX+1], pr_[TMAX+1]; static unsigned char okl[TMAX+1];
static void upper(const double *w, int per, int t, Pol *res, int *nabove){
  GWt = w; Gper = per; Gt = t; Gc = (w[t]-w[0])*inv[t]; int same = (t % per) == 0; double c = same ? 0 : Gc; if (same) Gc = 0;
  double mn = 1e300; int na = 0;
  for (int i = 1; i < t; i++){ okl[i] = 0; int k0 = (i % per) == 0, kt = ((t-i) % per) == 0;
    if (same && k0) continue; double s = (w[i]-w[0])*inv[i]; if (!(s > c)) continue; na++;
    okl[i] = (s < mn) || (k0 && s <= mn); if (s < mn) mn = s; (void)kt; }
  *nabove = na; memset(res,0,sizeof(Pol)); res->c[0] = 1; if (!na) return;
  nS = 0; mn = 1e300; static int tmp[TMAX+1]; int nt = 0;
  for (int i = t-1; i >= 1; i--){ int k0 = (i % per) == 0, kt = ((t-i) % per) == 0; if (same && k0) continue;
    double s = (w[i]-w[0])*inv[i]; if (!(s > c)) continue; double r = (w[i]-w[t])*inv[t-i];
    int ok = (r < mn) || (kt && r <= mn); if (r < mn) mn = r;
    if (ok && okl[i]) tmp[nt++] = i; }
  SP[nS] = 0; SW[nS++] = w[0]; for (int i = nt-1; i >= 0; i--){ SP[nS] = tmp[i]; SW[nS++] = w[tmp[i]]; } SP[nS] = t; SW[nS++] = w[t];
  memset(&Gres,0,sizeof Gres); Pol one; memset(&one,0,sizeof one); one.c[0] = 1; dfs(0, 1e300, &one); paddw(res, &Gres, 1);
}

/* open-down chains that are caps, starting at position 0 of the line: adds to C[n] (coefficient = edges) */
static Pol *CD; static double CW; static const double *cv; static int cper;
static int down_ok(int i, int j){ double s = (cv[j]-cv[i])*inv[j-i]; for (int k = i+1; k < j; k++) if (cv[k] <= cv[i] + s*(k-i)) return 0; return 1; }
static void cdfs(int i, double sl, int edges){
  if (edges >= KR-1) return;
  for (int j = i+1; j <= T && j < i+cper; j++){ double s = (cv[j]-cv[i])*inv[j-i]; if (s >= sl) continue; if (!down_ok(i,j)) continue;
    CD[j].c[edges+1] += CW; cdfs(j, s, edges+1); } }
static void chains_from0(const double *v, int per, Pol *C, double w){
  CD = C; CW = w; cv = v; cper = per; cdfs(0, 1e300, 0);
  int low = 1; for (int k = 1; k < per; k++) if (v[k] <= v[0]){ low = 0; break; }
  if (low) for (int m = 1; m*per <= T; m++) paddw(&C[m*per], &Dn[m], w);
}

static double *VB = NULL, *NB = NULL;
static Pol CM[64][64][TMAX+1], CP[64][64][TMAX+1];          /* group, coset, span */
static Pol PG[64][TMAX+1], RG[64][TMAX+1]; static double NG0[64][TMAX+1];
static double T3val; static double res1[KMAX+1], res2[KMAX+1];
static double sg(int a, int b, int c){ return 2*f[b]-f[a]-f[c]; }
static void h3(double r, double s, double q, double *tot){
  double A1 = r < 0 ? 1 : (r == 0 ? .5 : 0), A2 = s > 0 ? 1 : (s == 0 ? .5 : 0), A3 = q > 0 ? 1 : (q == 0 ? .5 : 0);
  double B1 = r > 0 ? 1 : (r == 0 ? .5 : 0), B2 = s < 0 ? 1 : (s == 0 ? .5 : 0), B3 = q < 0 ? 1 : (q == 0 ? .5 : 0); *tot += A1*A2*A3 + B1*B2*B3; }
static double three_line(void){
  double tot = 0; long cnt = 0; if (DIM == 0) return 1.0/24;
  if (DIM == 1){ int M = N-1; for (int a = 0; a < N; a++) for (int e = 0; e < N; e++) if ((a|e)&1) for (int x = 0; x < N; x++){
      int d = (a-e+N)&M; h3(a ? sg(x,(x+a)&M,(x+2*a)&M) : 0, e ? sg(x,(x+e)&M,(x+2*e)&M) : 0, d ? sg((x+2*e)&M,(x+a+e)&M,(x+2*a)&M) : 0, &tot); cnt++; } }
  else { for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) for (int e = 0; e < N; e++) for (int g = 0; g < N; g++){ if ((((a*g-b*e)%N)+N)%N != 1) continue;
      for (int x = 0; x < N; x++) for (int y = 0; y < N; y++){
        #define ID(x,y) (((x)%N)*N + (y)%N)
        h3(sg(ID(x,y),ID(x+a,y+b),ID(x+2*a,y+2*b)), sg(ID(x,y),ID(x+e,y+g),ID(x+2*e,y+2*g)), sg(ID(x+2*e,y+2*g),ID(x+a+e,y+b+g),ID(x+2*a,y+2*b)), &tot); cnt++; } } }
  return 0.25*tot/cnt; }

static void process_line_t(int l, int t){            /* 1-line statistics of line l at span t */
  int g = LI[l].grp, per = LI[l].per; const double *v = VB + (size_t)l*(T+1), *nv = NB + (size_t)l*(T+1);
  Pol U, L; int na, nb; upper(v, per, t, &U, &na); upper(nv, per, t, &L, &nb);
  if (t % per){ pmuladd(&PG[g][t], &U, &L, 1);
    if (!na){ paddw(&RG[g][t], &L, .5); NG0[g][t] += .5; } if (!nb){ paddw(&RG[g][t], &U, .5); NG0[g][t] += .5; } }
  else { int q = t/per; Pol wu = U, wl = L; wu.c[0] -= 1; wl.c[0] -= 1;
    if (q == 1){ pmuladd(&PG[g][t], &U, &L, 1); if (!na){ paddw(&RG[g][t], &L, .5); NG0[g][t] += .5; } if (!nb){ paddw(&RG[g][t], &U, .5); NG0[g][t] += .5; } }
    else { paddw(&PG[g][t], &Pn[q], 1); pmuladd(&PG[g][t], &wu, &Rn[q], 1); pmuladd(&PG[g][t], &wl, &Rn[q], 1);
      if (!na){ paddw(&RG[g][t], &Rn[q], .5); NG0[g][t] += .5*Pno[q]; } if (!nb){ paddw(&RG[g][t], &Rn[q], .5); NG0[g][t] += .5*Pno[q]; } } }
}
static double Wss(int s, int u){ int m = s > u ? s : u, l = s > u ? u : s; return (3.0*m - l)/((double)m*m); }

static void evaluate(double *tot){
  if (!VB){ VB = malloc(sizeof(double)*(size_t)nL*(T+1)); NB = malloc(sizeof(double)*(size_t)nL*(T+1)); }
  for (int l = 0; l < nL; l++){ const int *ix = IDX+LI[l].off; int per = LI[l].per; for (int i = 0; i <= T; i++){ double x = f[ix[i%per]]; VB[(size_t)l*(T+1)+i] = x; NB[(size_t)l*(T+1)+i] = -x; } }
  for (int g = 0; g < NG; g++){ for (int c = 0; c < GCOS[g]; c++){ memset(CM[g][c],0,sizeof(Pol)*(T+1)); memset(CP[g][c],0,sizeof(Pol)*(T+1)); } memset(PG[g],0,sizeof(Pol)*(T+1)); memset(RG[g],0,sizeof(Pol)*(T+1)); memset(NG0[g],0,sizeof(double)*(T+1)); }
  memset(Dn,0,sizeof Dn); memset(Hn,0,sizeof Hn);
  /* chain statistics of the unit phase: Dn(n) needs Dn at n/per < n, so iterate over scales */
  int scale = 1, minper = 1 << 30; for (int l = 0; l < nL; l++) if (GUNIT[LI[l].grp] && LI[l].per < minper) minper = LI[l].per;
  for (;;){                                         /* after k rounds Dn is exact for spans < minper^k */
    static Pol Dt[TMAX+1]; memset(Dt,0,sizeof Dt); double wt = 0; for (int g = 0; g < NG; g++) if (GUNIT[g]) wt += GW[g];
    for (int l = 0; l < nL; l++){ int g = LI[l].grp; if (!GUNIT[g]) continue; double w = .5*GW[g]/wt/GN[g];
      chains_from0(VB+(size_t)l*(T+1), LI[l].per, Dt, w); chains_from0(NB+(size_t)l*(T+1), LI[l].per, Dt, w); }
    memcpy(Dn,Dt,sizeof Dn); if (scale > T) break; scale *= minper; }
  for (int n = 1; n <= T; n++) for (int r = 1; r < KR; r++) Hn[n].c[r-1] = Dn[n].c[r];
  for (int l = 0; l < nL; l++){ int g = LI[l].grp; double w = (double)GCOS[g]/GN[g];
    chains_from0(VB+(size_t)l*(T+1), LI[l].per, CM[g][LI[l].coset], w); chains_from0(NB+(size_t)l*(T+1), LI[l].per, CP[g][LI[l].coset], w); }
  /* 1-line */
  memset(Pn,0,sizeof Pn); memset(Rn,0,sizeof Rn); Pn[1].c[0] = Rn[1].c[0] = 1; Pno[1] = 1;
  double wt = 0; for (int g = 0; g < NG; g++) if (GUNIT[g]) wt += GW[g];
  for (int pass = 0; pass < 2; pass++) for (int t = 2; t <= T; t++){
    for (int l = 0; l < nL; l++) if (GUNIT[LI[l].grp] == (pass == 0)) process_line_t(l, t);
    for (int g = 0; g < NG; g++) if (GUNIT[g] == (pass == 0)){ for (int r = 0; r < KR; r++){ PG[g][t].c[r] /= GN[g]; RG[g][t].c[r] /= GN[g]; } NG0[g][t] /= GN[g]; }
    if (pass == 0){ Pno[t] = 0; for (int g = 0; g < NG; g++) if (GUNIT[g]){ paddw(&Pn[t], &PG[g][t], GW[g]/wt); paddw(&Rn[t], &RG[g][t], GW[g]/wt); Pno[t] += NG0[g][t]*GW[g]/wt; } } }
  T3val = three_line();
  for (int k = 3; k <= KMAX; k++){ double a1 = 0, a2 = 0;
    for (int g = 0; g < NG; g++){ double s1 = 0, tail = 0; int nt = 0;
      for (int t = 2; t <= T; t++){ s1 += PG[g][t].c[k-2]/((double)t*t); if (t > T/2){ tail += PG[g][t].c[k-2]; nt++; } } s1 += tail/nt/(T+.5); a1 += GW[g]*s1;
      /* 2-line: vertices r on the upper line (r-1 edges), k-r on the lower line */
      double s2 = 0; int nc = GCOS[g];
      for (int r = 1; r < k; r++){ int q = k-r; if (r-1 >= KR || q-1 >= KR) continue;
        for (int c = 0; c < nc; c++){
          int cs[2], ncs; if (DIM == 1 && nc > 1){ ncs = 0; } else if (DIM == 2){ ncs = 2; cs[0] = (c+1)%nc; cs[1] = (c+nc-1)%nc; } else { ncs = 1; cs[0] = c; }
          static double cp[TMAX+1]; for (int s = 0; s <= T; s++){ cp[s] = 0; if (ncs) for (int z = 0; z < ncs; z++) cp[s] += CP[g][cs[z]][s].c[q-1]/ncs; else { for (int o = 1; o < nc; o += 2) cp[s] += CP[g][(c+o)%nc][s].c[q-1]/(nc/2); } }
          if (q == 1) cp[0] = 1;
          for (int s = 0; s <= T; s++){ double x = (r == 1) ? (s == 0) : CM[g][c][s].c[r-1]; if (x == 0) continue;
            for (int u = 0; u <= T; u++) if (cp[u] != 0 && (s || u)) s2 += x*cp[u]*Wss(s,u)/nc; } } }
      a2 += GW[g]*s2; }
    if (k == 3) a2 -= 4; if (k == 4) a2 -= 1;               /* area-1/2 triangles counted 3 times (weight 6 -> 2), unit parallelograms twice */
    res1[k] = a1; res2[k] = a2; static const double tl[4] = {1,3,3,1}; tot[k] = a1 + a2 + (k <= 6 ? T3val*tl[k-3] : 0); }
}

int main(int argc, char **argv){
  if (argc < 5) return 1; DIM = atoi(argv[2]); N = atoi(argv[3]); T = atoi(argv[4]); if (T > TMAX-2) T = TMAX-2; double p = 3/(M_PI*M_PI), tot[KMAX+1]; setup();
  if (!strcmp(argv[1],"eval")){ for (int i = 0; i < P; i++) f[i] = (5+i < argc) ? atof(argv[5+i]) : 0; evaluate(tot);
    printf("k        "); for (int k = 3; k <= KMAX; k++) printf(" %10d", k); printf("\n1-line   "); for (int k = 3; k <= KMAX; k++) printf(" %10.6f", res1[k]);
    printf("\n2-line   "); for (int k = 3; k <= KMAX; k++) printf(" %10.6f", res2[k]); printf("\ntotal    "); for (int k = 3; k <= KMAX; k++) printf(" %10.6f", tot[k]);
    printf("\nn^2 units"); for (int k = 3; k <= KMAX; k++) printf(" %10.6f", tot[k]*p);
    double e1 = tot[3]-tot[4]+tot[5]-tot[6]+tot[7]-tot[8]+tot[9], e2 = 3*tot[3]-4*tot[4]+5*tot[5]-6*tot[6]+7*tot[7]-8*tot[8]+9*tot[9];
    printf("\nEuler: %.6f (1/2)  %.6f (1)   3-line %.6f\n", e1*p, e2*p, T3val);
    if (getenv("ARR")) for (int t = 2; t <= (T < 40 ? T : 40); t++){ printf("%3d", t); for (int g = 0; g < NG; g++){ printf(" |"); for (int r = 1; r <= 5; r++) printf(" %.5f", PG[g][t].c[r]); } printf("\n"); }
    return 0; }
  if (!strcmp(argv[1],"anneal")){ u64 seed = strtoull(argv[5],0,10); long iters = atol(argv[6]); double Ta = atof(argv[7]), Tb = atof(argv[8]), sig = atof(argv[9]); double w[7] = {0};
    for (int k = 3; k <= 6; k++) w[k] = atof(argv[7+k]); rs ^= seed*0x9E3779B97F4A7C15ULL; for (int i = 0; i < 20; i++) rnd();
    for (int i = 0; i < P; i++) f[i] = (14+i < argc) ? atof(argv[14+i]) : 2*ru()-1;
    double cur = 0, best, bf[MAXPAR]; evaluate(tot); for (int k = 3; k <= 6; k++) cur += w[k]*tot[k]; best = cur; memcpy(bf,f,sizeof(double)*P);
    for (long it = 0; it < iters; it++){ double tp = Ta*pow(Tb/Ta,(double)it/iters); double sv[MAXPAR]; memcpy(sv,f,sizeof(double)*P); double r = ru();
      if (r < .6) f[rnd()%P] += sig*gauss()*exp(-3*ru()); else if (r < .8){ int a = (int)(rnd()%P), b = (int)(rnd()%P); double x = f[a]; f[a] = f[b]; f[b] = x; }
      else if (r < .9) f[rnd()%P] = 2.4*ru()-1.2; else for (int k = 0; k < P; k++) f[k] += .15*sig*gauss();
      evaluate(tot); double c = 0; for (int k = 3; k <= 6; k++) c += w[k]*tot[k];
      if (c <= cur || ru() < exp(-(c-cur)/tp)){ cur = c; if (c < best-1e-12){ best = c; memcpy(bf,f,sizeof(double)*P); } } else memcpy(f,sv,sizeof(double)*P); }
    memcpy(f,bf,sizeof(double)*P); evaluate(tot); double mn = 1e300, mx = -1e300; for (int i = 0; i < P; i++){ if (f[i] < mn) mn = f[i]; if (f[i] > mx) mx = f[i]; }
    printf("%.6f | n2: %.6f %.6f %.6f %.6f k7 %.5f | 1line6 %.5f 2line6 %.5f | seed %llu :", best, tot[3]*p, tot[4]*p, tot[5]*p, tot[6]*p, tot[7]*p, res1[6], res2[6], seed);
    for (int i = 0; i < P; i++) printf(" %.4f", (f[i]-mn)/(mx-mn)); printf("\n"); return 0; }
  return 0;
}
