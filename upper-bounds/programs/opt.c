/* opt.c -- expected number of empty triangles (units of p n^2, p = 3/pi^2) for
   lattice perturbations whose vertical displacement is a hierarchy of periodic tiers.
   A tier is a real function f on Z/N (1D: depends on x only) or on (Z/N)^2 (2D).
   Points in the same class are separated by the next tier: the same design with an
   independent random relabelling (translation, unit / GL2 multiplier, vertical flip).

   C3 = 2 + 3 sum_{s>=2} (nuD(s)+nuU(s))/s + sum_{t>=2} V3(t)/t^2 + T3
   nuD/nuU(s): probability that a pair at s lattice steps is open down / up
   V3(t)     : expected number of empty triangles whose base is a pair at t steps
   T3        : 3-line triangles.
   modes:
     opt eval  dim N T  h0 h1 ...            evaluate one design, print arrays
     opt anneal dim N T seed iters T0 T1 sigma [init heights...]
*/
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

#define TMAX 4100
#define MAXPAR 4096
#define MAXLINES 40000
typedef struct { int per, grp; int off; } Line;      /* period, group, offset into IDX */
static Line LI[MAXLINES]; static int nL = 0;
static int *IDX; static int nIDX = 0;
static int NG = 0; static double GW[16]; static int GN[16]; static int GUNIT[16];  /* group weights (sum 1), counts, unit flag */
static int DIM, N, P, T = 64;
static double f[MAXPAR];
static double inv[TMAX+1];

static int gcdi(int a, int b){ while (b){ int t = a%b; a = b; b = t; } return a < 0 ? -a : a; }
static void addline(int per, int grp, const int *ix){
  if (nL >= MAXLINES){ fprintf(stderr,"too many lines\n"); exit(1); }
  LI[nL].per = per; LI[nL].grp = grp; LI[nL].off = nIDX; memcpy(IDX+nIDX, ix, per*sizeof(int)); nIDX += per; nL++; GN[grp]++;
}
static void setup(void){
  int ix[4096]; IDX = malloc(sizeof(int)*4000000);
  for (int i = 1; i <= TMAX; i++) inv[i] = 1.0/i;
  if (DIM == 0){                               /* a single direction: one line with step 1, any period */
    P = N; GW[0] = 1; GUNIT[0] = 1; GN[0] = 0; NG = 1;
    for (int x0 = 0; x0 < N; x0++){ for (int i = 0; i < N; i++) ix[i] = (x0+i) % N; addline(N, 0, ix); }
    return;
  }
  if (DIM == 1){
    P = N;
    if (N & (N-1)){ fprintf(stderr,"1D: N must be a power of 2\n"); exit(1); }
    int m = 0; while ((1<<m) < N) m++;
    for (int j = 0; j < m; j++){              /* phase j: step 2^j * odd */
      double w = (j == 0 ? 2.0/3 + (1.0/3)/(N-1) : (1.0/3)*pow(2,-j)*N/(N-1.0));
      GW[NG] = w; GUNIT[NG] = (j == 0); GN[NG] = 0;
      int per = N >> j;
      for (int u = 1; u < per; u += 2){ if (per > 2 && u > per/2) break;     /* +-u equivalent */
        for (int x0 = 0; x0 < N; x0++){ for (int i = 0; i < per; i++) ix[i] = (x0 + ((i*u)<<j)) & (N-1); addline(per, NG, ix); } }
      NG++;
    }
  } else {
    P = N*N; GW[0] = 1; GUNIT[0] = 1; GN[0] = 0; NG = 1;
    for (int a = 0; a < N; a++) for (int b = 0; b < N; b++){
      if (gcdi(gcdi(a,b),N) != 1) continue;
      int na = (N-a)%N, nb = (N-b)%N; if (na < a || (na == a && nb < b)) continue;          /* +-d equivalent */
      double dup = 1; (void)dup;
      for (int x = 0; x < N; x++) for (int y = 0; y < N; y++){
        for (int i = 0; i < N; i++) ix[i] = ((x + a*i)%N)*N + (y + b*i)%N; addline(N, 0, ix); }
    }
  }
}

static double nuD[TMAX+1], nuU[TMAX+1], V3[TMAX+1];             /* unit phase */
static double gD[16][TMAX+1], gU[16][TMAX+1], gV[16][TMAX+1];
static int SYM = 1;
static double T3val;

/* contribution of one line for all t; next-tier arrays: nD, nU, nV (unit phase) */
static double vbuf[TMAX+1], m0[TMAX+1], rt[TMAX+1];
static void one_t(const double *v, const double *ms, int per, int t, double *oD, double *oU, double *oV){
  double c = ms[t], v0 = v[0], vt = v[t]; int same = (t % per) == 0;
  double V = 0; int nab = 0, nbe = 0;
  for (int i = 1; i < t; i++) rt[i] = (v[i]-vt)*inv[t-i];
  /* upper: need m0 minimal from the left and rt minimal from the right among points above the chord */
  static unsigned char okL[TMAX+1];
  double mnA = 1e300, mxB = -1e300;
  if (!same){
    int cls0 = 0;
    for (int i = 1; i < t; i++){
      double s = ms[i];
      if (s > c){ nab++; okL[i] = (s < mnA) || (i % per == 0 && s <= mnA); if (s < mnA) mnA = s; }
      else { nbe++; okL[i] = (s > mxB) || (i % per == 0 && s >= mxB); if (s > mxB) mxB = s; }
    }
    (void)cls0;
    mnA = 1e300; mxB = -1e300;
    for (int i = t-1; i >= 1; i--){
      double s = ms[i], r = rt[i];
      int st = (t-i) % per == 0;
      if (s > c){ int ok = (r < mnA) || (st && r <= mnA); if (r < mnA) mnA = r;
        if (ok && okL[i]) V += (i % per == 0) ? nuD[i/per] : (st ? nuD[(t-i)/per] : 1.0); }
      else { int ok = (r > mxB) || (st && r >= mxB); if (r > mxB) mxB = r;
        if (ok && okL[i]) V += (i % per == 0) ? nuU[i/per] : (st ? nuU[(t-i)/per] : 1.0); }
    }
    if (nbe == 0) *oD += 1; if (nab == 0) *oU += 1;
    *oV += V;
  } else {
    int q = t/per; double pu = nuU[q], pd = nuD[q];
    for (int i = 1; i < t; i++){ if (i % per == 0) continue; double s = ms[i];
      if (v[i] > v0){ nab++; okL[i] = s < mnA; if (s < mnA) mnA = s; } else { nbe++; okL[i] = s > mxB; if (s > mxB) mxB = s; } }
    if (pu != 0 || pd != 0){
      int ca = 0, cb = 0; mnA = 1e300; mxB = -1e300;
      for (int i = t-1; i >= 1; i--){ if (i % per == 0) continue; double r = rt[i];
        if (v[i] > v0){ int ok = r < mnA; if (ok) mnA = r; if (ok && okL[i]) ca++; }
        else { int ok = r > mxB; if (ok) mxB = r; if (ok && okL[i]) cb++; } }
      V += ca*pu + cb*pd;
    }
    V += (q >= 2) ? V3[q] : 0;
    if (nbe == 0) *oD += pd; if (nab == 0) *oU += pu;
    *oV += V;
  }
}
static double *VB = NULL, *MB = NULL;                 /* expanded lines */
static double Tail(const double *a){ double s = 0; int n = 0; for (int t = T/2+1; t <= T; t++){ s += a[t]; n++; } return s/n; }

static double sgnmid(int i0, int i1, int i2){ return 2*f[i1]-f[i0]-f[i2]; }
static double three_line(void){
  double tot = 0; long cnt = 0; if (DIM == 0) return 1.0/24;
  if (DIM == 1){
    for (int a = 0; a < N; a++) for (int e = 0; e < N; e++){ if (!((a|e)&1)) continue;
      for (int x = 0; x < N; x++){ int M = N-1;
        /* I=x, J=x+2a, K=x+2e; midpoints x+a, x+e, x+a+e */
        double r = a ? sgnmid(x,(x+a)&M,(x+2*a)&M) : 0, s = e ? sgnmid(x,(x+e)&M,(x+2*e)&M) : 0;
        int dd = (a-e+N)&M; double q = dd ? sgnmid((x+2*e)&M,(x+a+e)&M,(x+2*a)&M) : 0;
        double A1 = r < 0 ? 1 : (r == 0 ? .5 : 0), A2 = s > 0 ? 1 : (s == 0 ? .5 : 0), A3 = q > 0 ? 1 : (q == 0 ? .5 : 0);
        double B1 = r > 0 ? 1 : (r == 0 ? .5 : 0), B2 = s < 0 ? 1 : (s == 0 ? .5 : 0), B3 = q < 0 ? 1 : (q == 0 ? .5 : 0);
        tot += A1*A2*A3 + B1*B2*B3; cnt++; } }
  } else {
    for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) for (int e = 0; e < N; e++) for (int g = 0; g < N; g++){
      if (((a*g - b*e) % N + N) % N != 1) continue;
      #define ID(x,y) (((x)%N)*N + (y)%N)
      for (int x = 0; x < N; x++) for (int y = 0; y < N; y++){
        double r = sgnmid(ID(x,y), ID(x+a,y+b), ID(x+2*a,y+2*b)), s = sgnmid(ID(x,y), ID(x+e,y+g), ID(x+2*e,y+2*g));
        double q = sgnmid(ID(x+2*e,y+2*g), ID(x+a+e,y+b+g), ID(x+2*a,y+2*b));
        double A1 = r < 0 ? 1 : (r == 0 ? .5 : 0), A2 = s > 0 ? 1 : (s == 0 ? .5 : 0), A3 = q > 0 ? 1 : (q == 0 ? .5 : 0);
        double B1 = r > 0 ? 1 : (r == 0 ? .5 : 0), B2 = s < 0 ? 1 : (s == 0 ? .5 : 0), B3 = q < 0 ? 1 : (q == 0 ? .5 : 0);
        tot += A1*A2*A3 + B1*B2*B3; cnt++; } }
  }
  return 0.25*tot/cnt;
}

static double cost(double *t1, double *t2){
  if (!VB){ VB = malloc(sizeof(double)*(size_t)nL*(T+1)); MB = malloc(sizeof(double)*(size_t)nL*(T+1)); }
  for (int l = 0; l < nL; l++){ double *v = VB + (size_t)l*(T+1), *m = MB + (size_t)l*(T+1); const int *ix = IDX + LI[l].off; int per = LI[l].per;
    for (int i = 0; i <= T; i++) v[i] = f[ix[i % per]];
    for (int i = 1; i <= T; i++) m[i] = (v[i]-v[0])*inv[i]; }
  memset(gD,0,sizeof gD); memset(gU,0,sizeof gU); memset(gV,0,sizeof gV);
  nuD[1] = nuU[1] = 1; V3[1] = 0;
  for (int pass = 0; pass < 2; pass++)
  for (int t = 2; t <= T; t++){
    for (int l = 0; l < nL; l++){ int g = LI[l].grp; if (GUNIT[g] != (pass == 0)) continue;
      one_t(VB + (size_t)l*(T+1), MB + (size_t)l*(T+1), LI[l].per, t, &gD[g][t], &gU[g][t], &gV[g][t]); }
    if (pass == 0){ double sD = 0, sU = 0, sV = 0; int n = 0;
      for (int g = 0; g < NG; g++) if (GUNIT[g]){ sD += gD[g][t]; sU += gU[g][t]; sV += gV[g][t]; n += GN[g]; }
      sD /= n; sU /= n; sV /= n; if (SYM){ double h = 0.5*(sD+sU); nuD[t] = nuU[t] = h; } else { nuD[t] = sD; nuU[t] = sU; } V3[t] = sV; }
  }
  double A1 = 0, A2 = 0;
  for (int g = 0; g < NG; g++){
    double s1 = 0, s2 = 0; for (int t = 2; t <= T; t++){ gD[g][t] /= GN[g]; gU[g][t] /= GN[g]; gV[g][t] /= GN[g]; }
    for (int t = 2; t <= T; t++){ s1 += gV[g][t]/((double)t*t); s2 += (gD[g][t]+gU[g][t])/t; }
    s1 += Tail(gV[g])/(T+0.5);
    A1 += GW[g]*s1; A2 += GW[g]*3*s2;
  }
  T3val = three_line();
  if (t1) *t1 = A1; if (t2) *t2 = 2 + A2;
  return A1 + 2 + A2 + T3val;
}

int main(int argc, char **argv){
  if (argc < 5){ fprintf(stderr,"usage\n"); return 1; }
  DIM = atoi(argv[2]); N = atoi(argv[3]); T = atoi(argv[4]); if (T > TMAX) T = TMAX;
  double p = 3/(M_PI*M_PI);
  setup();
  if (!strcmp(argv[1],"eval")){
    for (int i = 0; i < P; i++) f[i] = (5+i < argc) ? atof(argv[5+i]) : 0;
    double t1, t2, c = cost(&t1,&t2);
    printf("C3 = %.6f  (x p = %.6f)   1-line %.6f  2-line %.6f  3-line %.6f   lines=%d\n", c, c*p, t1, t2, T3val, nL);
    if (getenv("ARR")){ for (int t = 2; t <= (T < 40 ? T : 40); t++){ printf("%3d", t); for (int g = 0; g < NG; g++) printf("  | %.5f %.5f %.5f", gD[g][t], gU[g][t], gV[g][t]); printf("\n"); } }
    return 0;
  }
  if (!strcmp(argv[1],"anneal")){
    u64 seed = strtoull(argv[5],0,10); long iters = atol(argv[6]); double Ta = atof(argv[7]), Tb = atof(argv[8]), sig = atof(argv[9]);
    rs ^= seed*0x9E3779B97F4A7C15ULL; for (int i = 0; i < 20; i++) rnd();
    for (int i = 0; i < P; i++) f[i] = (10+i < argc) ? atof(argv[10+i]) : 2*ru()-1;
    double cur = cost(0,0), best = cur; double bf[MAXPAR]; memcpy(bf,f,sizeof(double)*P);
    for (long it = 0; it < iters; it++){
      double tp = Ta*pow(Tb/Ta, (double)it/iters); double sv[MAXPAR]; memcpy(sv,f,sizeof(double)*P);
      double r = ru();
      if (r < 0.6){ int k = (int)(rnd()%P); f[k] += sig*gauss()*exp(-3*ru()); }
      else if (r < 0.8){ int k = (int)(rnd()%P), j = (int)(rnd()%P); double tt = f[k]; f[k] = f[j]; f[j] = tt; }
      else if (r < 0.9){ int k = (int)(rnd()%P); f[k] = 2.4*ru()-1.2; }
      else { for (int k = 0; k < P; k++) f[k] += 0.15*sig*gauss(); }
      double c = cost(0,0);
      if (c <= cur || ru() < exp(-(c-cur)/tp)){ cur = c; if (c < best - 1e-12){ best = c; memcpy(bf,f,sizeof(double)*P); } }
      else memcpy(f,sv,sizeof(double)*P);
      if ((it+1) % (iters/10 > 0 ? iters/10 : 1) == 0){ fprintf(stderr,"%ld T=%.5f cur=%.6f best=%.6f (%.6f)\n", it+1, tp, cur, best, best*p); }
    }
    memcpy(f,bf,sizeof(double)*P); double mn = 1e300, mx = -1e300; for (int i = 0; i < P; i++){ if (f[i] < mn) mn = f[i]; if (f[i] > mx) mx = f[i]; }
    double t1, t2, c = cost(&t1,&t2);
    printf("best %.6f x p = %.6f  1-line %.6f 2-line %.6f 3-line %.6f seed %llu :", c, c*p, t1, t2, T3val, seed);
    for (int i = 0; i < P; i++) printf(" %.4f", (f[i]-mn)/(mx-mn)); printf("\n");
    return 0;
  }
  return 0;
}
