// count.cpp -- exact numbers of k-holes (k = 3..8) of the sets P_m and of Horton's perturbation, in O(m^4) steps.
// Usage: count m F|H [seed]     seed 0 (default): tau_l(i) = (-1)^(l-th binary digit of i); otherwise random signs.
// One-line holes: chains over every base, from the definition.  Two-line holes: (cups on a line) x (caps on the next line).
// Three-line holes: triangles whose three side midpoints are lattice points moved outwards.  Vertical lines are included.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <numeric>
#include <random>
#include <algorithm>
typedef long long ll;
static int m; static bool horton; static std::vector<ll> Hi, Lo;       // value of the perturbation at x, split into two halves
static ll S;                                                            // larger than every coefficient that can occur in orient()
static inline int orient(int xi, int xk, int xj, ll i, ll k, ll j) {   // +1 if k lies above the segment ij (positions i<k<j)
    ll h = (Hi[xk]-Hi[xi])*(j-i) - (Hi[xj]-Hi[xi])*(k-i); if (h) return h > 0 ? 1 : -1;
    ll l = (Lo[xk]-Lo[xi])*(j-i) - (Lo[xj]-Lo[xi])*(k-i); return l > 0 ? 1 : l < 0 ? -1 : 0;
}
static const int R = 8;                                                // at most R-1 interior vertices / chain elements are recorded
struct Poly { ll c[R]; Poly() { memset(c, 0, sizeof c); } };
// sum of q^(number of interior vertices) over the chains above (sg=1) or below (sg=-1) the base 0t of x0, x0+a, ...
static Poly chains(int x0, int a, int t, int sg) {
    static thread_local std::vector<int> A; A.clear(); A.push_back(0);
    for (int k = 1; k < t; k++) if (orient(x0, x0+k*a, x0+t*a, 0, k, t) == sg) A.push_back(k);
    A.push_back(t); int n = (int)A.size(); Poly res; res.c[0] = 1; if (n == 2) return res;
    struct E { int p, q; Poly w; }; static thread_local std::vector<std::vector<E>> in; in.assign(n, {});
    for (int p = 0; p < n; p++) { int last = -1;
        for (int q = p+1; q < n; q++) { if (p == 0 && q == n-1) continue;
            if (last >= 0 && orient(x0+A[p]*a, x0+A[last]*a, x0+A[q]*a, A[p], A[last], A[q]) != sg) continue;   // a point between them lies inside
            last = q; E e; e.p = p; e.q = q;
            if (p == 0) e.w.c[0] = 1;
            else for (auto &d : in[p]) if (orient(x0+A[d.p]*a, x0+A[p]*a, x0+A[q]*a, A[d.p], A[p], A[q]) == sg) for (int r = 0; r+1 < R; r++) e.w.c[r+1] += d.w.c[r];
            in[q].push_back(e); } }
    for (auto &d : in[n-1]) for (int r = 0; r < R; r++) res.c[r] += d.w.c[r];
    return res;
}
int main(int argc, char **argv) {
    m = atoi(argv[1]); horton = argv[2][0] == 'H'; int seed = argc > 3 ? atoi(argv[3]) : 0; std::mt19937 rng(seed);
    int L = 1; while ((1 << L) < m) L++; if (L % 2) L++;
    std::vector<std::vector<int>> tau(L); for (int l = 0; l < L; l++) { tau[l].resize(1 << l); for (auto &s : tau[l]) s = seed ? ((rng() & 1) ? 1 : -1) : 1; }
    auto T = [&](int l, int x) { return tau[l][x & ((1<<l)-1)]*(((x >> l) & 1) ? -1 : 1); };
    Hi.assign(m, 0); Lo.assign(m, 0); int half = horton ? L/2 : L/2 + (L/2) % 2; S = horton ? 1 << 12 : 1 << 14;
    for (int x = 0; x < m; x++) for (int l = 0; l < L; l++) { ll &V = l < half ? Hi[x] : Lo[x];
        if (horton) V = V*S + T(l, x); else if (l % 2 == 0) V = V*S + 2*T(l, x) + T(l+1, x); }
    std::vector<std::vector<int>> gcdt(m, std::vector<int>(m)); for (int a = 0; a < m; a++) for (int b = 0; b < m; b++) gcdt[a][b] = std::gcd(a, b);
    ll one[2*R] = {0}, two[2*R] = {0}, three = 0, tri3 = 0, par2 = 0;
    // ---- one-line holes
    #pragma omp parallel
    { ll o[2*R] = {0};
      #pragma omp for schedule(dynamic,1)
      for (int job = 0; job < m*m; job++) { int a = job/m, x0 = job%m, s = a ? a : 1;                    // a = 0: vertical lines, positions are y
        for (int t = 2; x0+t*s < m; t++) { ll w = 0;
            if (a == 0) w = m; else for (int b = 0; b*t < m; b++) if (gcdt[a][b] == 1) w += (b ? 2 : 1)*(ll)(m-t*b);
            if (!w) continue; Poly u = chains(x0, s, t, 1), l = chains(x0, s, t, -1);
            for (int i = 0; i < R; i++) if (u.c[i]) for (int j = 0; j < R; j++) if (i+j) o[i+j+2] += w*u.c[i]*l.c[j]; } }
      #pragma omp critical
      for (int i = 0; i < 2*R; i++) one[i] += o[i]; }
    // ---- numbers of cups (0) and caps (1) with r elements among the first N points of x0, x0+a, ...
    std::vector<std::vector<std::vector<Poly>>> C[2]; for (int d = 0; d < 2; d++) { C[d].resize(m); for (int a = 1; a < m; a++) C[d][a].resize(m); }
    #pragma omp parallel for schedule(dynamic,1)
    for (int job = m; job < m*m; job++) for (int d = 0; d < 2; d++) { int a = job/m, x0 = job%m, sg = d ? 1 : -1, N = (m-1-x0)/a+1;
        std::vector<Poly> end(N); struct E { int p; Poly w; }; std::vector<std::vector<E>> in(N);            // cups: points between two consecutive elements lie below the pair
        for (int p = 0; p < N; p++) { end[p].c[1] += 1; int last = -1;
            for (int q = p+1; q < N; q++) {
                if (last >= 0 && orient(x0+p*a, x0+last*a, x0+q*a, p, last, q) != sg) continue;              // for caps all points between lie above the pair
                last = q; E e; e.p = p; e.w.c[2] = 1;
                for (auto &g : in[p]) if (orient(x0+g.p*a, x0+p*a, x0+q*a, g.p, p, q) == sg) for (int r = 2; r+1 < R; r++) e.w.c[r+1] += g.w.c[r];
                in[q].push_back(e); for (int r = 2; r < R; r++) end[q].c[r] += e.w.c[r]; } }
        auto &V = C[d][a][x0]; V.resize(N+1); for (int n = 1; n <= N; n++) for (int r = 0; r < R; r++) V[n].c[r] = V[n-1].c[r]+end[n-1].c[r]; }
    // ---- two-line holes
    #pragma omp parallel
    { ll o[2*R] = {0}, t3 = 0, p2 = 0; std::vector<int> X, NN;
      #pragma omp for schedule(dynamic,1)
      for (int job = 0; job < (m-1)*(2*m-1); job++) { int a = job/(2*m-1)+1, b = job%(2*m-1)-(m-1); if (gcdt[a][abs(b)] != 1) continue;
        int c0 = b > 0 ? -b*(m-1) : 0, c1 = a*(m-1)-(b < 0 ? b*(m-1) : 0); X.assign(c1-c0+2, -1); NN.assign(c1-c0+2, 0);   // lines a y - b x = c
        for (int x = 0; x < m; x++) for (int y = 0; y < m; y++) { int px = x-a, py = y-b; if (px >= 0 && py >= 0 && py < m) continue;     // (x,y) is the first point of its line
            int n1 = (m-1-x)/a+1; if (b > 0) n1 = std::min(n1, (m-1-y)/b+1); if (b < 0) n1 = std::min(n1, y/(-b)+1);
            int c = a*y-b*x-c0; X[c] = x; NN[c] = n1; }
        for (int c = 0; c < c1-c0; c++) if (NN[c] && NN[c+1]) { const Poly &u = C[0][a][X[c]][NN[c]], &d = C[1][a][X[c+1]][NN[c+1]];
            for (int r = 1; r < R; r++) if (u.c[r]) for (int s = 1; s < R; s++) if (r+s >= 3) o[r+s] += u.c[r]*d.c[s];
            t3 += (ll)(NN[c]-1)*NN[c+1]+(ll)(NN[c+1]-1)*NN[c]; p2 += (ll)(NN[c]-1)*(NN[c+1]-1); } }
      #pragma omp critical
      { for (int i = 0; i < 2*R; i++) two[i] += o[i]; tri3 += t3; par2 += p2; } }
    { const Poly &u = C[0][1][0][m], &d = C[1][1][0][m]; for (int r = 1; r < R; r++) for (int s = 1; s < R; s++) if (r+s >= 3) two[r+s] += (ll)(m-1)*u.c[r]*d.c[s];
      tri3 += (ll)(m-1)*2*m*(m-1); par2 += (ll)(m-1)*(m-1)*(m-1); }
    if (tri3 % 3 || par2 % 2) { printf("inconsistent\n"); return 1; }
    two[3] -= 2*(tri3/3); two[4] -= par2/2;                              // triangles of area 1/2 were found three times, parallelograms of area 1 twice
    // ---- three-line holes: A, B = A+2v, C = A+2u, det(v,u) = 1, counterclockwise; every triangle is found three times
    std::vector<signed char> mid(m*m, 0); for (int a = 1; a < m; a++) for (int x = 0; x+2*a < m; x++) mid[a*m+x] = (signed char)orient(x, x+a, x+2*a, 0, 1, 2);
    auto outside = [&](int x, int y, int a, int b) {                      // is the midpoint of the side (x,y) -> (x+2a,y+2b) moved to the right of this direction?
        if (a > 0) return mid[a*m+x] < 0; if (a < 0) return mid[-a*m+x+2*a] > 0; return b > 0 ? mid[b*m+y] > 0 : mid[-b*m+y+2*b] < 0; };
    #pragma omp parallel for schedule(dynamic,1) reduction(+:three)
    for (int a = -(m-1)/2; a <= (m-1)/2; a++) for (int b = -(m-1)/2; b <= (m-1)/2; b++) { if (gcdt[abs(a)][abs(b)] != 1) continue;
        for (int c = -(m-1)/2; c <= (m-1)/2; c++) { int lo = -(m-1)/2, hi = (m-1)/2;                       // u = (c,d), a d - b c = 1
            if (a) { if ((1+b*c) % a) continue; lo = hi = (1+b*c)/a; if (abs(lo) > (m-1)/2) continue; } else if (b*c != -1) continue;
            for (int d = lo; d <= hi; d++) { int x0 = std::max({0, -2*a, -2*c}), x1 = std::min({m-1, m-1-2*a, m-1-2*c}), y0 = std::max({0, -2*b, -2*d}), y1 = std::min({m-1, m-1-2*b, m-1-2*d});
                for (int x = x0; x <= x1; x++) for (int y = y0; y <= y1; y++) if (outside(x, y, a, b) && outside(x+2*a, y+2*b, c-a, d-b) && outside(x+2*c, y+2*d, -c, -d)) three++; } } }
    if (three % 3) { printf("inconsistent\n"); return 1; } three /= 3;
    ll tot[2*R] = {0}; for (int k = 3; k < 2*R; k++) tot[k] = one[k]+two[k]; tot[3] += three; tot[4] += 3*three; tot[5] += 3*three; tot[6] += three;
    printf("m=%d %s seed %d  one-line %lld %lld %lld %lld  two-line %lld %lld %lld %lld  three-line %lld\n", m, horton ? "Horton" : "P_m", seed, one[3], one[4], one[5], one[6], two[3], two[4], two[5], two[6], three);
    printf("X3..X8 = %lld %lld %lld %lld %lld %lld   X9+ = %lld", tot[3], tot[4], tot[5], tot[6], tot[7], tot[8], tot[9]+tot[10]+tot[11]+tot[12]+tot[13]);
    double n2 = (double)m*m*m*m; printf("   /m^4: %.4f %.4f %.4f %.4f", tot[3]/n2, tot[4]/n2, tot[5]/n2, tot[6]/n2);
    ll n = (ll)m*m; printf("   Euler %s\n", tot[3]-tot[4]+tot[5]-tot[6]+tot[7]-tot[8] == n*(n-1)/2-n+1 ? "ok" : "FAILS"); return 0;
}
