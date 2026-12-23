/* kh.c -- empty convex k-gons (k-holes) in Barany-Valtr type sets
   Lambda* = grid with vertical perturbation eta(x) (design 1) and a much
   smaller horizontal perturbation eta'(y) (design 2).  Orientation is
   combinatorial: lattice determinant if nonzero, otherwise the design.
   modes:
     kh brute m seed [design...]   generic hole count on the m x m set
     kh struct m seed [design...]  per-base structured count (same set)
     kh mc nprime nper tmax seed [design...]   asymptotic constants (units n^2)
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define _USE_MATH_DEFINES
#include <math.h>

typedef long long i64;
typedef unsigned long long u64;
#define KP 14              /* polynomial length (vertex counts 0..KP-1) */

static u64 smix(u64 z){ z += 0x9E3779B97F4A7C15ULL; z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;
  z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static u64 rs = 0x2545F4914F6CDD1DULL;
static u64 rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }
static double rndu(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }

/* ------------------------------------------------------------------ */
/* designs.  tier(sd,x,l): value of tier l (0 = most significant).     */
/* DT 0: random Horton: tier l = level l, +-1, random orientation per   */
/*       (level, class mod 2^l).                                        */
/* DT 1: Horton with merged levels: tier = G levels, weights K^(G-1-j)  */
/* DT 2: correlated Horton: orientation bit of class c at level l is    */
/*       equal to that of its parent class with prob DRHO (else flipped) */
/* DT 3: mixed radix: radices from DRAD[], random permutation heights   */
static int DT = 0, DG = 2, DK = 4; static int DW[16], DWSET = 0; static double DRHO = 0.5;
static int DRAD[64], NRAD = 0;
static int PH[64][16]; static int PDIH = 1;
static int TCOUP = 0; static int TR = 2; static i64 HT[64]; static int ONLY1 = 0; static int TMIN = 2; static int ODDONLY = 0;   /* tree blocks */   /* pattern heights per level; PDIH: random dihedral relabel */
static u64 SD1 = 1001, SD2 = 2002;
#define NT 62

static int ORAC = 0, NEED = 0, NEED_L = 0; static u64 NEED_C = 0; static signed char FV[64][256];
static int ALLP = 0;       /* 'plus': every sign +, i.e. a deterministic set */
static int hbit(u64 sd, int l, u64 cls){
  if (ALLP) return 0;
  if (ORAC && sd == SD1){
    if (cls >= 256 || l >= 64){ fprintf(stderr, "oracle range\n"); exit(1); }
    int v = FV[l][cls]; if (v >= 0) return v;
    if (!NEED){ NEED = 1; NEED_L = l; NEED_C = cls; } return 0;
  }
  return (int)(smix(sd ^ smix(((u64)(l+1)<<52) ^ cls)) & 1); }

static int orbit(u64 sd, int l, u64 cls){      /* orientation bit for DT 2 */
  if (l == 0) return hbit(sd, 0, 0);
  u64 par = cls & ((1ULL<<(l-1))-1);
  int pb = orbit(sd, l-1, par);
  /* parent's own subclass position: is cls in the upper half of parent? */
  int up = (int)((cls>>(l-1))&1) ^ pb;          /* 1 if cls is the upper child */
  u64 h = smix(sd ^ smix(((u64)(l+1)<<52) ^ cls ^ 0x5555ULL));
  double r = (h>>11)*(1.0/9007199254740992.0);
  int same = r < DRHO;
  /* "same": child orientation copies parent orientation if cls upper, else flips */
  int b = same ? (pb ^ (up?0:1)) : (pb ^ (up?1:0));
  return b;
}

static i64 lev(u64 sd, i64 x, int l){
  u64 cls = (l==0) ? 0 : ((u64)x & ((1ULL<<l)-1));
  int bit = (int)((x>>l)&1);
  int s = (DT==2) ? orbit(sd, l, cls) : hbit(sd, l, cls);
  return (bit ^ s) ? 1 : -1;
}
static i64 tier(u64 sd, i64 x, int l){
  if (DT == 0 || DT == 2) return lev(sd, x, l);
  if (DT == 1){ i64 v = 0; if (DWSET){ for (int j = 0; j < DG; j++) v += (i64)DW[j]*lev(sd, x, l*DG+j); return v; }
    for (int j = 0; j < DG; j++) v = v*DK + lev(sd, x, l*DG+j); return v; }
  if (DT == 3){                       /* mixed radix, all levels far apart; radix 2 after the list */
    u64 B = 1; for (int j = 0; j < l; j++){ B *= (u64)(j < NRAD ? DRAD[j] : 2); if (B > (1ULL<<40)) return 0; }
    int b = (l < NRAD) ? DRAD[l] : 2; u64 cls = (u64)x % B; int dig = (int)(((u64)x / B) % (u64)b);
    /* random permutation of b digits for (l,cls): rank of dig */
    u64 h = smix(sd ^ smix(((u64)(l+1)<<52) ^ cls));
    int perm[16]; for (int i = 0; i < b; i++) perm[i] = i;
    for (int i = b-1; i > 0; i--){ h = smix(h); int j = (int)(h % (u64)(i+1)); int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp; }
    return perm[dig];
  }
  if (DT == 4){
    u64 B = 1; for (int j = 0; j < l; j++){ B *= (u64)(j < NRAD ? DRAD[j] : 2); if (B > (1ULL<<40)) return 0; }
    int b = (l < NRAD) ? DRAD[l] : 2; u64 cls = (u64)x % B; int dig = (int)(((u64)x / B) % (u64)b);
    if (l >= NRAD){ int s = hbit(sd, l, cls); return ((dig ^ s) ? 1 : -1); }
    int idx = dig;
    if (PDIH){ u64 h = smix(sd ^ smix(((u64)(l+1)<<52) ^ cls ^ 0xABCDULL)); int sh = (int)(h % (u64)b); int rf = (int)((h>>32)&1);
      idx = rf ? ((sh - dig) % b + b) % b : (dig + sh) % b; }
    return PH[l][idx];
  }
  if (DT == 6){                       /* blocks of TR binary levels, leaf heights HT[], Horton flips */
    int base = l*TR; if (base + TR > 62) return 0;
    int idx = 0;
    for (int i = 0; i < TR; i++){
      int lv = base + i; u64 cls = (lv == 0) ? 0 : ((u64)x & ((1ULL<<lv)-1));
      int fl;
      if (i == 0 || TCOUP == 0) fl = hbit(sd, lv, cls);
      else { u64 c0 = cls & ~(1ULL<<(lv-1)); int b0 = (int)((cls>>(lv-1))&1); fl = hbit(sd, lv, c0) ^ (TCOUP == 2 ? b0 : 0); }
      int bit = (int)((x>>lv)&1) ^ fl;
      idx = idx*2 + bit;
    }
    return HT[idx];
  }
  if (DT == 5){ if (l >= 2) return 0; return (i64)(smix(sd ^ smix((u64)x*2 + (u64)l)) >> 34); }
  return 0;
}
static int ntiers(void){ if (DT==1) return NT/DG; if (DT==3 || DT==4) return 42; if (DT==5) return 2; if (DT==6) return 62/TR; return NT; }

static long long norient = 0;
static int orient(i64 px,i64 py,i64 qx,i64 qy,i64 rx,i64 ry){
  i64 det = (qx-px)*(ry-py) - (rx-px)*(qy-py);
  norient++;
  if (det) return det > 0 ? 1 : -1;
  int nt = ntiers();
  if (px == qx && px == rx){
    for (int l = 0; l < nt; l++){
      i64 a = tier(SD2,py,l), b = tier(SD2,qy,l), c = tier(SD2,ry,l);
      i64 D = (qy-py)*(c-a) - (ry-py)*(b-a);
      if (D) return D > 0 ? -1 : 1;
    }
    return 0;
  }
  for (int l = 0; l < nt; l++){
    i64 a = tier(SD1,px,l), b = tier(SD1,qx,l), c = tier(SD1,rx,l);
    i64 D = (qx-px)*(c-a) - (rx-px)*(b-a);
    if (D) return D > 0 ? 1 : -1;
  }
  return 0;
}

/* ------------------------------------------------------------------ */
typedef struct { i64 x, y; } P2;
static int MG = 0;                 /* grid size, 0 = infinite lattice */
static int ingrid(i64 x, i64 y){ return MG == 0 || (x >= 0 && y >= 0 && x < MG && y < MG); }
static int ORI(P2 a, P2 b, P2 c){ return orient(a.x,a.y,b.x,b.y,c.x,c.y); }

#define LMAX 8200
#define EMAX 4000000
#define LPRE 64
static P2 LP[LMAX]; static int LN;
static i64 LDX, LDY;                       /* step of the current line */
static int wcv[LPRE][LMAX]; static unsigned wst[LPRE][LMAX]; static unsigned GEN = 1;
static inline int wget(int l, int s){
  if (wst[l][s] != GEN){ wst[l][s] = GEN;
    wcv[l][s] = (int)(LDX != 0 ? tier(SD1, LP[s].x, l) : tier(SD2, LP[s].y, l)); }
  return wcv[l][s];
}
/* orientation of three points of the current line, by index */
static int lori(int i, int j, int k){
  int nt = ntiers(); if (nt > LPRE) nt = LPRE;
  norient++;
  for (int l = 0; l < nt; l++){
    i64 a = wget(l,i), b = wget(l,j), c = wget(l,k);
    i64 D = (i64)(j-i)*(c-a) - (i64)(k-i)*(b-a);
    if (D){ int s = D > 0 ? 1 : -1; return LDX != 0 ? (LDX > 0 ? s : -s) : (LDY > 0 ? -s : s); }
  }
  return ORI(LP[i], LP[j], LP[k]);   /* deeper levels: generic */
}
static int ehead[LMAX], ein[LMAX], enext[EMAX], eto[EMAX], efrom[EMAX], einnext[EMAX], NE;
static double ecnt[EMAX][KP];
static int overflow = 0;

static int buildline(P2 *buf, i64 x0, i64 y0, i64 dx, i64 dy, int S){
  int n = 0; LDX = dx; LDY = dy; GEN++; if (S > LMAX-2) S = LMAX-2;
  for (int s = 0; s <= S; s++){ i64 x = x0 + s*dx, y = y0 + s*dy; if (!ingrid(x,y)) break; buf[n].x = x; buf[n].y = y; n++; }
  return n;
}
/* contiguous in-grid run of P0 + s d, s = 0..S (may start after s = 0) */
static int buildrun(P2 *buf, i64 x0, i64 y0, i64 dx, i64 dy, int S){
  int n = 0; LDX = dx; LDY = dy; GEN++; if (S > LMAX-2) S = LMAX-2;
  for (int s = 0; s <= S; s++){ i64 x = x0 + s*dx, y = y0 + s*dy;
    if (!ingrid(x,y)){ if (n) break; else continue; } buf[n].x = x; buf[n].y = y; n++; }
  return n;
}

/* chains on LP[0..LN-1]; out=+1: outside is left of travel direction.
   rel: NULL = all interior points relevant/allowed; else mask.
   endpoints 0 and LN-1 always allowed as vertices.
   poly[r] += number of valid chains with r vertices.                   */
static void chains_slow(int out, int sfix, int efix, const char *rel, double *poly){
  int n = LN; NE = 0;
  for (int i = 0; i < n; i++){ ehead[i] = -1; ein[i] = -1; }
  #define ALLOWED(i) ((i)==0 || (i)==n-1 || !rel || rel[i])
  for (int a = 0; a < n-1; a++){
    if (!ALLOWED(a)) continue;
    if (sfix && a == 0) {} /* fine */
    int ws = -1;
    for (int b = a+1; b < n; b++){
      int ok = (ws < 0) || lori(a, b, ws) == out;
      if (ok && ALLOWED(b)){
        if (NE >= EMAX){ overflow = 1; return; }
        eto[NE] = b; efrom[NE] = a; enext[NE] = ehead[a]; ehead[a] = NE;
        einnext[NE] = ein[b]; ein[b] = NE;
        for (int r = 0; r < KP; r++) ecnt[NE][r] = 0;
        NE++;
      }
      int relb = (b < n-1) && (!rel || rel[b]);
      if (relb){ if (ws < 0 || lori(a, ws, b) == -out) ws = b; }
    }
  }
  /* initialise first edges */
  for (int a = 0; a < n-1; a++){
    if (sfix && a != 0) continue;
    if (!ALLOWED(a)) continue;
    for (int e = ehead[a]; e >= 0; e = enext[e]) ecnt[e][2] += 1;
  }
  /* propagate in order of the middle vertex */
  for (int b = 1; b < n-1; b++){
    for (int ei = ein[b]; ei >= 0; ei = einnext[ei]){
      int a = efrom[ei]; int any = 0;
      for (int r = 0; r < KP; r++) if (ecnt[ei][r] != 0) { any = 1; break; }
      if (!any) continue;
      for (int eo = ehead[b]; eo >= 0; eo = enext[eo]){
        int c = eto[eo];
        if (lori(a, b, c) != -out) continue;
        for (int r = 1; r < KP; r++) ecnt[eo][r] += ecnt[ei][r-1];
      }
    }
  }
  /* collect */
  if (efix){
    for (int ei = ein[n-1]; ei >= 0; ei = einnext[ei]) for (int r = 0; r < KP; r++) poly[r] += ecnt[ei][r];
    if (n == 1) poly[1] += 1;
  } else {
    for (int e = 0; e < NE; e++) for (int r = 0; r < KP; r++) poly[r] += ecnt[e][r];
    if (sfix) poly[1] += 1;
    else { for (int i = 0; i < n; i++) if (ALLOWED(i)) poly[1] += 1; }
  }
  #undef ALLOWED
}


/* ---- DEO visibility: all pairs (a,b) of the (filtered) sequence such that every
   sequence point strictly between lies on the `out` side of a->b.            */
static int SEQ[LMAX], NS;                  /* filtered indices into LP */
static int qh[LMAX], qt[LMAX];             /* queue head/tail per sequence position */
static int qv[EMAX], qn[EMAX], NQ;
static int VOUT;
static int eA[EMAX], eB[EMAX], NV;
static void proceed(int i, int j){
  while (qh[i] >= 0){
    int h = qv[qh[i]];
    if (lori(SEQ[h], SEQ[i], SEQ[j]) != -VOUT) break;
    proceed(h, j);
    qh[i] = qn[qh[i]]; if (qh[i] < 0) qt[i] = -1;
  }
  if (NV >= EMAX || NQ >= EMAX){ overflow = 1; return; }
  eA[NV] = i; eB[NV] = j; NV++;
  qv[NQ] = i; qn[NQ] = -1; if (qt[j] >= 0) qn[qt[j]] = NQ; else qh[j] = NQ; qt[j] = NQ; NQ++;
}
static void chains(int out, int sfix, int efix, const char *rel, double *poly){
  int n = LN;
  NS = 0;
  for (int i = 0; i < n; i++) if (i == 0 || i == n-1 || !rel || rel[i]) SEQ[NS++] = i;
  for (int i = 0; i < NS; i++){ qh[i] = qt[i] = -1; }
  NQ = 0; NV = 0; VOUT = out;
  for (int i = 0; i + 1 < NS; i++) proceed(i, i+1);
  if (overflow) return;
  /* adjacency in sequence positions */
  NE = 0;
  for (int i = 0; i < NS; i++){ ehead[i] = -1; ein[i] = -1; }
  for (int v = 0; v < NV; v++){
    int a = eA[v], b = eB[v];
    eto[NE] = b; efrom[NE] = a; enext[NE] = ehead[a]; ehead[a] = NE;
    einnext[NE] = ein[b]; ein[b] = NE;
    for (int r = 0; r < KP; r++) ecnt[NE][r] = 0;
    NE++;
  }
  for (int e = 0; e < NE; e++) if (!sfix || efrom[e] == 0) ecnt[e][2] += 1;
  for (int b = 1; b < NS-1; b++){
    for (int ei = ein[b]; ei >= 0; ei = einnext[ei]){
      int a = efrom[ei]; int any = 0;
      for (int r = 0; r < KP; r++) if (ecnt[ei][r] != 0){ any = 1; break; }
      if (!any) continue;
      for (int eo = ehead[b]; eo >= 0; eo = enext[eo]){
        int c = eto[eo];
        if (lori(SEQ[a], SEQ[b], SEQ[c]) != -out) continue;
        for (int r = 1; r < KP; r++) ecnt[eo][r] += ecnt[ei][r-1];
      }
    }
  }
  if (efix){
    for (int ei = ein[NS-1]; ei >= 0; ei = einnext[ei]) for (int r = 0; r < KP; r++) poly[r] += ecnt[ei][r];
    if (NS == 1) poly[1] += 1;
  } else {
    for (int e = 0; e < NE; e++) for (int r = 0; r < KP; r++) poly[r] += ecnt[e][r];
    if (sfix) poly[1] += 1; else poly[1] += NS;
  }
}

static void pmul(const double *A, const double *B, double *C){
  for (int k = 0; k < KP; k++){ double s = 0; for (int i = 0; i <= k; i++) s += A[i]*B[k-i]; C[k] = s; }
}

static i64 egcd(i64 a, i64 b, i64 *x, i64 *y){ if (b == 0){ *x = 1; *y = 0; return a; } i64 x1, y1; i64 g = egcd(b, a % b, &x1, &y1); *x = y1; *y = x1 - (a/b)*y1; return g; }
static i64 modinv(i64 a, i64 m){ i64 x, y; a %= m; if (a < 0) a += m; egcd(a, m, &x, &y); x %= m; if (x < 0) x += m; return x; }
static i64 gcdll(i64 a, i64 b){ if (a < 0) a = -a; if (b < 0) b = -b; while (b){ i64 t = a % b; a = b; b = t; } return a; }

/* q+(d): lattice vector e with ex in [0,a), a*ey - b*ex = 1 (d=(a,b), a>0) */
static void qplus(i64 a, i64 b, i64 *ex, i64 *ey){
  if (a == 1){ *ex = 0; *ey = 1; return; }
  i64 x = modinv(((-b) % a + a) % a, a);
  *ex = x; *ey = (1 + b*x) / a;
}

static int SCAP = 4096;

/* prime base I->J (J-I primitive, t=jx-ix>0) : 2-line prime polygons */
static void base_prime(P2 I, P2 J, double *out){
  i64 t = J.x - I.x, u = J.y - I.y;
  i64 ex, ey; qplus(t, u, &ex, &ey);
  double gu[KP], gl[KP], pa[KP], pb[KP];
  static P2 tmp[LMAX];
  /* family A */
  int SA = (ex == 0) ? SCAP : (int)(((t-1)/ex) < SCAP ? (t-1)/ex : SCAP);
  memset(gu,0,sizeof gu); memset(gl,0,sizeof gl);
  LN = buildline(LP, I.x, I.y, ex, ey, SA); chains(+1, 1, 0, NULL, gu);
  LN = buildline(LP, J.x, J.y, -ex, -ey, SA); chains(+1, 1, 0, NULL, gl);
  pmul(gu, gl, pa);
  /* family B */
  i64 bx = ex - t, by = ey - u; i64 SBl = t / (t - ex); int SB = (int)(SBl < SCAP ? SBl : SCAP);
  memset(gu,0,sizeof gu); memset(gl,0,sizeof gl);
  LN = buildline(LP, J.x, J.y, bx, by, SB); chains(-1, 1, 0, NULL, gu);
  LN = buildline(LP, I.x, I.y, -bx, -by, SB); chains(-1, 1, 0, NULL, gl);
  pmul(gu, gl, pb);
  (void)tmp;
  for (int k = 3; k < KP; k++) out[k] += pa[k] + pb[k];
  int k1 = ingrid(I.x+ex, I.y+ey), l1 = ingrid(J.x-ex, J.y-ey);
  out[3] -= k1 + l1; out[4] -= (k1 && l1);
}

/* non-prime base: I, d=(a,b) primitive, t>=2 steps.  adds to o1 (1-line),
   o2 (2-line non-prime), o3 (3-line).  */
static char relL[LMAX], relR[LMAX];
static void base_nonprime(P2 I, i64 a, i64 b, int t, double *o1, double *o2, double *o3){
  P2 J = { I.x + t*a, I.y + t*b };
  double U[KP], L[KP], pr[KP];
  /* 1-line */
  LN = buildline(LP, I.x, I.y, a, b, t);
  if (LN != t+1) return;               /* J outside grid: not a base */
  for (int s = 1; s < t; s++){ int o = ORI(I, J, LP[s]); relL[s] = (o > 0); relR[s] = (o < 0); }
  memset(U,0,sizeof U); memset(L,0,sizeof L);
  chains(+1, 1, 1, relL, U);
  chains(-1, 1, 1, relR, L);
  pmul(U, L, pr);
  for (int k = 3; k + 2 < KP; k++) o1[k] += pr[k+2];
  if (a == 0 || ONLY1) return;         /* vertical: only 1-line */
  /* 2-line non-prime */
  i64 ex, ey; qplus(a, b, &ex, &ey);
  double Lc[KP], W[KP];
  /* above: chain on line(IJ) with polygon on the left (out=-1), fixed ends */
  memset(Lc,0,sizeof Lc); LN = t+1; buildline(LP, I.x, I.y, a, b, t); chains(-1, 1, 1, NULL, Lc);
  memset(W,0,sizeof W); LN = buildrun(LP, I.x+ex, I.y+ey, a, b, t-1);
  if (LN > 0){ chains(+1, 0, 0, NULL, W); pmul(Lc, W, pr); for (int k = 3; k < KP; k++) o2[k] += pr[k]; }
  /* below */
  memset(Lc,0,sizeof Lc); LN = t+1; buildline(LP, I.x, I.y, a, b, t); chains(+1, 1, 1, NULL, Lc);
  memset(W,0,sizeof W); LN = buildrun(LP, I.x+a-ex, I.y+b-ey, a, b, t-1);
  if (LN > 0){ chains(-1, 0, 0, NULL, W); pmul(Lc, W, pr); for (int k = 3; k < KP; k++) o2[k] += pr[k]; }
  /* 3-line */
  if (t == 2){
    P2 R = { I.x + a, I.y + b };
    P2 K = { I.x + 2*ex, I.y + 2*ey }, S = { I.x + ex, I.y + ey }, T = { I.x + a + ex, I.y + b + ey };
    if (ingrid(K.x,K.y)){
      if (ORI(I,J,R) < 0 && ORI(I,K,S) > 0 && ORI(K,J,T) > 0){ o3[3] += 1; o3[4] += 3; o3[5] += 3; o3[6] += 1; }
    }
    P2 K2 = { J.x - 2*ex, J.y - 2*ey }, S2 = { I.x + a - ex, I.y + b - ey }, T2 = { J.x - ex, J.y - ey };
    if (ingrid(K2.x,K2.y)){
      if (ORI(I,J,R) > 0 && ORI(I,K2,S2) < 0 && ORI(K2,J,T2) < 0){ o3[3] += 1; o3[4] += 3; o3[5] += 3; o3[6] += 1; }
    }
  }
}

/* ------------------------------------------------------------------ */
static P2 *PTS; static int NP;
static P2 PIV;
static int cmpang(const void *A, const void *B){
  const P2 *a = (const P2*)A, *b = (const P2*)B;
  int o = ORI(PIV, *a, *b); return o > 0 ? -1 : (o < 0 ? 1 : 0);
}
static int LISTMODE = 0;
static void brute(int m, double *cnt){
  int n = m*m; P2 *pt = malloc(sizeof(P2)*n);
  for (int x = 0; x < m; x++) for (int y = 0; y < m; y++){ pt[x*m+y].x = x; pt[x*m+y].y = y; }
  P2 *Q = malloc(sizeof(P2)*n);
  int *f = NULL; size_t fsz = 0;
  char *emp = malloc((size_t)n*n);
  for (int p = 0; p < n; p++){
    int nq = 0; for (int q = p+1; q < n; q++) Q[nq++] = pt[q];
    PIV = pt[p]; qsort(Q, nq, sizeof(P2), cmpang);
    for (int i = 0; i < nq; i++) for (int j = i+1; j < nq; j++){
      int e = 1; for (int r = i+1; r < j; r++) if (ORI(Q[i], Q[j], Q[r]) > 0){ e = 0; break; }
      emp[(size_t)i*nq+j] = (char)e;
    }
    size_t need = (size_t)nq*nq*KP; if (need > fsz){ free(f); f = malloc(need*sizeof(int)); fsz = need; }
    for (int j = 0; j < nq; j++) for (int i = 0; i < j; i++){
      int *fij = f + ((size_t)i*nq+j)*KP; for (int k = 0; k < KP; k++) fij[k] = 0;
      if (!emp[(size_t)i*nq+j]) continue;
      fij[3] = 1;
      if (LISTMODE) printf("P %lld %lld %lld %lld %lld %lld\n", pt[p].x, pt[p].y, Q[i].x, Q[i].y, Q[j].x, Q[j].y);
      for (int h = 0; h < i; h++){
        if (!emp[(size_t)h*nq+i]) continue;
        if (ORI(Q[h], Q[i], Q[j]) <= 0) continue;
        int *fhi = f + ((size_t)h*nq+i)*KP;
        for (int k = 4; k < KP; k++) fij[k] += fhi[k-1];
      }
      for (int k = 3; k < KP; k++) cnt[k] += fij[k];
    }
  }
  free(pt); free(Q); free(f); free(emp);
}

static void structured(int m, double *c1, double *c2p, double *c2n, double *c3){
  int n = m*m;
  for (int p = 0; p < n; p++) for (int q = 0; q < n; q++){
    P2 I = { p / m, p % m }, J = { q / m, q % m };
    if (!(J.x > I.x || (J.x == I.x && J.y > I.y))) continue;
    i64 dx = J.x - I.x, dy = J.y - I.y; i64 g = gcdll(dx, dy);
    double b4[KP]; for (int k=0;k<KP;k++) b4[k]=c1[k]+c2p[k]+c2n[k]+c3[k];
    if (g == 1){ if (dx > 0) base_prime(I, J, c2p); }
    else base_nonprime(I, dx/g, dy/g, (int)g, c1, c2n, c3);
    if (LISTMODE){ double d3 = c1[3]+c2p[3]+c2n[3]+c3[3]-b4[3]; if (d3 != 0) printf("B %lld %lld %lld %lld %.0f\n", I.x, I.y, J.x, J.y, d3); }
  }
}

static void parse_design(int argc, char **argv, int i0){
  for (int i = i0; i < argc; i++){
    if (!strcmp(argv[i], "horton")) DT = 0;
    else if (!strcmp(argv[i], "merge") && i+2 < argc){ DT = 1; DG = atoi(argv[++i]); DK = atoi(argv[++i]); }
    else if (!strcmp(argv[i], "corr") && i+1 < argc){ DT = 2; DRHO = atof(argv[++i]); }
    else if (!strcmp(argv[i], "radix") && i+1 < argc){ DT = 3; const char *s = argv[++i]; NRAD = 0;
      while (*s && NRAD < 62){ DRAD[NRAD++] = (int)strtol(s, (char**)&s, 10); if (*s == ',') s++; } }
    else if (!strcmp(argv[i], "scap") && i+1 < argc) SCAP = atoi(argv[++i]);
    else if (!strcmp(argv[i], "iid")) DT = 5;
    else if (!strcmp(argv[i], "only1")) ONLY1 = 1;
    else if (!strcmp(argv[i], "plus")) ALLP = 1;
    else if (!strcmp(argv[i], "oddonly")) ODDONLY = 1;
    else if (!strcmp(argv[i], "tcoup") && i+1 < argc) TCOUP = atoi(argv[++i]);
    else if (!strcmp(argv[i], "tmin") && i+1 < argc) TMIN = atoi(argv[++i]);
    else if (!strcmp(argv[i], "tree") && i+1 < argc){ DT = 6; const char *s = argv[++i]; int n = 0;
      while (*s && n < 64){ HT[n++] = strtoll(s, (char**)&s, 10); if (*s == ',') s++; }
      TR = 0; while ((1<<TR) < n) TR++; }
    else if (!strcmp(argv[i], "mergew") && i+1 < argc){ DT = 1; DWSET = 1; const char *s = argv[++i]; DG = 0;
      while (*s && DG < 16){ DW[DG++] = (int)strtol(s, (char**)&s, 10); if (*s == ',') s++; } }
    else if (!strcmp(argv[i], "fixed")) PDIH = 0;
    else if (!strcmp(argv[i], "pat") && i+1 < argc){ DT = 4; NRAD = 0; const char *s = argv[++i];
      while (*s){ int b = (int)strtol(s, (char**)&s, 10); if (*s == ':') s++; DRAD[NRAD] = b;
        for (int j = 0; j < b; j++){ PH[NRAD][j] = (int)strtol(s, (char**)&s, 10); if (*s == ',') s++; }
        NRAD++; if (*s == '/') s++; } }
  }
}

static void pr(const char *name, const double *c, double scale){
  printf("%-10s", name); for (int k = 3; k <= 8; k++) printf(" %14.6f", c[k]*scale); printf("\n");
}

int main(int argc, char **argv){
  if (argc < 2){ fprintf(stderr, "usage\n"); return 1; }

  if (!strcmp(argv[1], "ctest")){
    u64 seed = strtoull(argv[2], 0, 10); int len = atoi(argv[3]); int reps = atoi(argv[4]);
    SD1 = smix(seed*2+1); SD2 = smix(seed*2+2); rs = smix(seed*7+3)|1; MG = 0; parse_design(argc, argv, 5);
    int bad = 0;
    for (int it = 0; it < reps; it++){
      i64 a, b; do { a = 1 + (i64)(rnd()%1000); b = (i64)(rnd()%2001) - 1000; } while (gcdll(a,b) != 1);
      if (it % 3 == 0) a = -a;
      LN = buildline(LP, 1LL<<29, 1LL<<30, a, b, len-1);
      char rel[LMAX]; for (int i = 0; i < LN; i++) rel[i] = (rnd() & 1);
      for (int mode = 0; mode < 8; mode++){
        int out = (mode & 1) ? 1 : -1, sfix = (mode>>1)&1, efix = (mode>>2)&1;
        double p1[KP] = {0}, p2[KP] = {0};
        const char *rr = (it & 1) ? rel : NULL;
        chains(out, sfix, efix, rr, p1); chains_slow(out, sfix, efix, rr, p2);
        for (int k = 0; k < KP; k++) if (p1[k] != p2[k]){ bad++; if (bad < 5) printf("mismatch it=%d mode=%d k=%d %g %g\n", it, mode, k, p1[k], p2[k]); break; }
      }
    }
    printf("ctest done, mismatches = %d\n", bad); return 0;
  }

  if (!strcmp(argv[1], "vt")){
    /* per-t expected 1-line counts V_k(t), k=3..6 */
    long nper = atol(argv[2]); int tmax = atoi(argv[3]); u64 seed = strtoull(argv[4], 0, 10);
    SD1 = smix(seed*2+1); SD2 = smix(seed*2+2); rs = smix(seed*7+3) | 1; MG = 0; ONLY1 = 1;
    parse_design(argc, argv, 5);
    const i64 A = 1LL<<18;
    for (int t = 2; t <= tmax; t++){
      double o1[KP] = {0}, o2[KP] = {0}, o3[KP] = {0};
      for (long it = 0; it < nper; it++){
        i64 a, b; do { a = 1 + (i64)(rnd() % (u64)A); b = (i64)(rnd() % (u64)(2*A+1)) - A; } while (gcdll(a,b) != 1);
        P2 I = { (1LL<<29) + (i64)(rnd() % (1ULL<<29)), (1LL<<30) + (i64)(rnd() % (1ULL<<29)) };
        base_nonprime(I, a, b, t, o1, o2, o3);
      }
      printf("%d", t); for (int k = 3; k <= 7; k++) printf(" %.5f", o1[k]/nper); printf("\n");
    }
    return 0;
  }

  if (!strcmp(argv[1], "vz")){
    /* per-t 1-line counts at fixed phase: x-step a = odd << phase.  vz nper tmin tmax step phase seed [design] */
    long nper = atol(argv[2]); int tmin = atoi(argv[3]), tmax = atoi(argv[4]), step = atoi(argv[5]), ph = atoi(argv[6]);
    u64 seed = strtoull(argv[7], 0, 10);
    SD1 = smix(seed*2+1); SD2 = smix(seed*2+2); rs = smix(seed*7+3) | 1; MG = 0; ONLY1 = 1;
    parse_design(argc, argv, 8);
    for (int t = tmin; t <= tmax; t += step){
      double o1[KP] = {0}, o2[KP] = {0}, o3[KP] = {0}; double s1 = 0, s2 = 0;
      for (long it = 0; it < nper; it++){
        i64 a = ((i64)(rnd() % (1ULL<<17))*2 + 1) << ph;
        P2 I = { (1LL<<29) + (i64)(rnd() % (1ULL<<29)), (1LL<<30) + (i64)(rnd() % (1ULL<<29)) };
        double before = o1[3];
        base_nonprime(I, a, 1, t, o1, o2, o3);
        double v = o1[3] - before; s1 += v; s2 += v*v;
      }
      double m = s1/nper, se = sqrt((s2/nper - m*m)/nper);
      printf("%d", t); for (int k = 3; k <= 7; k++) printf(" %.5f", o1[k]/nper); printf("  se3=%.5f\n", se); fflush(stdout);
    }
    return 0;
  }
  if (!strcmp(argv[1], "exact")){
    /* exact E[V_k(t)] by branching over the design's random bits.  phase 0: x = i, phase 1: x = 2i */
    int tmax = atoi(argv[2]); int phase = atoi(argv[3]);
    SD1 = 12345; SD2 = 67890; MG = 0; parse_design(argc, argv, 4); ORAC = 1;
    memset(FV, -1, sizeof FV);
    for (int t = (TMIN > 2 ? TMIN : 2); t <= tmax; t++){
      if (ODDONLY && !(t & 1)) continue;
      double acc[KP] = {0}; long leaves = 0;
      /* explicit DFS stack of decisions */
      int stL[512]; u64 stC[512]; int depth = 0; int dir[512];
      for (;;){
        NEED = 0;
        double o1[KP] = {0}, o2[KP] = {0}, o3[KP] = {0};
        P2 I = { 0, 0 };
        base_nonprime(I, phase ? 2 : 1, 0, t, o1, o2, o3);
        if (NEED){
          if (depth >= 512){ fprintf(stderr, "depth\n"); return 1; }
          stL[depth] = NEED_L; stC[depth] = NEED_C; dir[depth] = 0; FV[NEED_L][NEED_C] = 0; depth++;
          continue;
        }
        double w = ldexp(1.0, -depth); leaves++;
        for (int k = 0; k < KP; k++) acc[k] += w*o1[k];
        /* backtrack */
        while (depth > 0 && dir[depth-1] == 1){ depth--; FV[stL[depth]][stC[depth]] = -1; }
        if (depth == 0) break;
        dir[depth-1] = 1; FV[stL[depth-1]][stC[depth-1]] = 1;
      }
      printf("%d", t); for (int k = 3; k <= 7; k++) printf(" %.12f", acc[k]); printf("   leaves=%ld\n", leaves); fflush(stdout);
    }
    return 0;
  }
  if (!strcmp(argv[1], "mc")){
    /* asymptotic constants, infinite lattice; output per p_n (multiply by 3/pi^2 for n^2 units) */
    long nprime = atol(argv[2]); long nper = atol(argv[3]); int tmax = atoi(argv[4]);
    u64 seed = strtoull(argv[5], 0, 10);
    SD1 = smix(seed*2+1); SD2 = smix(seed*2+2); rs = smix(seed*7+3) | 1; MG = 0;
    parse_design(argc, argv, 6);
    double c2p[KP] = {0}, c1a[KP] = {0}, c1b[KP] = {0}, c2n[KP] = {0}, c3[KP] = {0};
    const i64 T0 = 1LL<<28;
    if (ONLY1) nprime = 0;
    for (long it = 0; it < nprime; it++){
      i64 t, u;
      do { t = T0 + (i64)(rnd() % (u64)T0); u = (i64)(rnd() % (u64)(2*T0+1)) - T0; } while (gcdll(t,u) != 1);
      P2 I = { (1LL<<29) + (i64)(rnd() % (1ULL<<29)), (1LL<<30) + (i64)(rnd() % (1ULL<<29)) };
      P2 J = { I.x + t, I.y + u };
      base_prime(I, J, c2p);
    }
    for (int k = 0; k < KP; k++) c2p[k] /= (nprime ? (double)nprime : 1.0);
    const i64 A = 1LL<<18;
    for (int t = TMIN; t <= tmax; t++){
      long nt = (t <= 32) ? nper : (long)((double)nper*32.0/t); if (nt < 1) nt = 1;
      double o1[KP] = {0}, o2[KP] = {0}, o3[KP] = {0};
      for (long it = 0; it < nt; it++){
        i64 a, b;
        do { a = 1 + (i64)(rnd() % (u64)A); b = (i64)(rnd() % (u64)(2*A+1)) - A; } while (gcdll(a,b) != 1);
        P2 I = { (1LL<<29) + (i64)(rnd() % (1ULL<<29)), (1LL<<30) + (i64)(rnd() % (1ULL<<29)) };
        base_nonprime(I, a, b, t, o1, o2, o3);
      }
      int pow2 = (t & (t-1)) == 0;
      for (int k = 0; k < KP; k++){
        double w = 1.0/((double)t*t*nt);
        if (pow2) c1a[k] += o1[k]*w; else c1b[k] += o1[k]*w;
        c2n[k] += o2[k]*w; c3[k] += o3[k]*w;
      }
    }
    double tot[KP]; for (int k = 0; k < KP; k++) tot[k] = c2p[k]+c1a[k]+c1b[k]+c2n[k]+c3[k];
    printf("# per p_n ; k = 3..8   design DT=%d  nprime=%ld nper=%ld tmax=%d scap=%d overflow=%d\n", DT, nprime, nper, tmax, SCAP, overflow);
    pr("2prime", c2p, 1); pr("2nonpr", c2n, 1); pr("1pow2", c1a, 1); pr("1other", c1b, 1); pr("3line", c3, 1); pr("total", tot, 1);
    double p = 3.0/(M_PI*M_PI); pr("n2units", tot, p);
    return 0;
  }
  if (!strcmp(argv[1], "brute") || !strcmp(argv[1], "struct")){
    int m = atoi(argv[2]); u64 seed = strtoull(argv[3], 0, 10);
    SD1 = smix(seed*2+1); SD2 = smix(seed*2+2); MG = m;
    parse_design(argc, argv, 4);
    if (getenv("KHLIST")) LISTMODE = 1;
    double c[KP] = {0};
    if (!strcmp(argv[1], "brute")){ brute(m, c); pr("brute", c, 1); }
    else {
      double c1[KP]={0}, c2p[KP]={0}, c2n[KP]={0}, c3[KP]={0};
      structured(m, c1, c2p, c2n, c3);
      for (int k = 0; k < KP; k++) c[k] = c1[k]+c2p[k]+c2n[k]+c3[k];
      pr("1-line", c1, 1); pr("2-prime", c2p, 1); pr("2-nonpr", c2n, 1); pr("3-line", c3, 1); pr("struct", c, 1);
    }
    /* hull size by gift wrapping */
    i64 n = (i64)m*m; int h = 0;
    { P2 start = {0,0}, cur = start;
      do { P2 nx = {-1,-1}; int have = 0;
        for (int x = 0; x < m; x++) for (int y = 0; y < m; y++){
          P2 q = {x,y}; if (q.x == cur.x && q.y == cur.y) continue;
          if (!have || ORI(cur, nx, q) < 0){ nx = q; have = 1; } }
        cur = nx; h++; } while (!(cur.x == start.x && cur.y == start.y) && h <= 4*m+4); }
    /* Euler checks */
    double e1 = n - (double)n*(n-1)/2, e2 = n - (double)n*(n-1);
    for (int k = 3; k < KP; k++){ double sg = (k%2) ? 1 : -1; e1 += sg*c[k]; e2 += sg*k*c[k]; }
    printf("euler1 (should be 1) = %.1f   euler2 = %.1f (interior pts = %lld, hull %d)   overflow=%d\n", e1, e2, n - h, h, overflow);
    return 0;
  }
  return 0;
}
