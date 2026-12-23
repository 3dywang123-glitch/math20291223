// oneline.cpp -- brute force for the averages E_t in Propositions 11-14 of the paper.
//
//   oneline TMIN TMAX SEED MODE
//
// SEED 0: tau_l(i) = (-1)^(l-th binary digit of i); SEED > 0: a random signature.  For every t, every type (0 = F, 1 = F',
// 2 = H) and v_2(a) <= 2 (types F, F') the polynomial U_t L_t is averaged over all x and a modulo 2^(v_2(a)+R), 2^R > 2t.
// Output: type, v_2(a), t, coefficients of q^0 ... q^6.
// MODE 0 (t <= 15): all subsets of {1,...,t-1} are tested for being the set of interior vertices of a hole, straight from
//                   the definition of a hole.
// MODE 1:           dynamic programming over upper and lower chains.
// Heights are compared term by term, exactly as for delta -> 0.  oneline_compare.py compares the output with the paper.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <random>
typedef long long ll;
static int L = 14; static std::vector<std::vector<int>> sgn; static bool horton;
static int tau(int l, ll i) { int c = (int)(i & ((1LL<<l)-1)); return ((i>>l)&1) ? -sgn[l][c] : sgn[l][c]; }
static const int MAXT = 80, TERMS = 14; static int term[MAXT][TERMS], nt, t;
static void fill(ll x, ll a) {                                         // the terms of f(x+ia), i = 0..t
    nt = horton ? L : L/2;
    for (int i = 0; i <= t; i++) { ll X = x+(ll)i*a; for (int j = 0; j < nt; j++) term[i][j] = horton ? tau(j, X) : 2*tau(2*j, X)+tau(2*j+1, X); } }
static int above(int i, int k, int j) {                                // +1 if k lies above the pair ij, -1 if below; i < k < j
    for (int s = 0; s < nt; s++) { int d = (j-i)*term[k][s] - ((j-k)*term[i][s] + (k-i)*term[j][s]); if (d) return d > 0 ? 1 : -1; }
    printf("collinear points\n"); exit(1); }
static signed char ab[MAXT][MAXT][MAXT];
static void by_definition(ll *S) {
    for (int i = 0; i < t; i++) for (int j = i+2; j <= t; j++) for (int k = i+1; k < j; k++) ab[i][k][j] = (signed char)above(i, k, j);
    for (int m = 0; m < (1<<(t-1)); m++) { std::vector<int> U{0}, W{0};  // vertices above and below the base 0t
        for (int k = 1; k < t; k++) if (m>>(k-1)&1) (ab[0][k][t] > 0 ? U : W).push_back(k);
        int size = (int)(U.size()+W.size())-2; if (size > 6) continue; U.push_back(t); W.push_back(t); bool ok = true;
        for (size_t q = 1; q+1 < U.size() && ok; q++) ok = ab[U[q-1]][U[q]][U[q+1]] > 0;                      // convex position
        for (size_t q = 1; q+1 < W.size() && ok; q++) ok = ab[W[q-1]][W[q]][W[q+1]] < 0;
        for (int k = 1; k < t && ok; k++) { if (m>>(k-1)&1) continue; bool up = ab[0][k][t] > 0; auto &C = up ? U : W;   // no other point inside
            if (C.size() == 2) continue;
            for (size_t q = 0; q+1 < C.size(); q++) if (C[q] < k && k < C[q+1]) ok = up ? ab[C[q]][k][C[q+1]] > 0 : ab[C[q]][k][C[q+1]] < 0; }
        if (ok) S[size]++; } }
static void chains(int side, ll *P) {                                  // number of chains on one side by the number of interior vertices
    std::vector<int> V{0}; for (int k = 1; k < t; k++) if (above(0, k, t) == side) V.push_back(k); V.push_back(t); int n = (int)V.size();
    std::vector<std::vector<int>> in(n);                               // in[j]: possible predecessors i of V[j], no point between them inside
    for (int i = 0; i < n; i++) { int best = -1;
        for (int j = i+1; j < n; j++) { bool ok = best < 0 || above(V[i], V[best], V[j]) == side; if (ok) { in[j].push_back(i); best = j; } } }
    typedef std::array<ll, 8> Poly; std::vector<std::vector<Poly>> f(n);
    for (int j = 0; j < n; j++) { f[j].resize(in[j].size());
        for (size_t e = 0; e < in[j].size(); e++) { int i = in[j][e]; Poly q; q.fill(0);
            if (i == 0) q[0] = 1; else for (size_t e2 = 0; e2 < in[i].size(); e2++) if (above(V[in[i][e2]], V[i], V[j]) == side) for (int d = 0; d < 7; d++) q[d+1] += f[i][e2][d];
            f[j][e] = q; } }
    for (int d = 0; d < 8; d++) P[d] = 0; bool base = false;
    for (size_t e = 0; e < in[n-1].size(); e++) { if (in[n-1][e] == 0) base = true; for (int d = 0; d < 8; d++) P[d] += f[n-1][e][d]; }
    if (!base) P[0]++; }                                               // the base 0t itself is always a chain without interior vertices
int main(int argc, char **argv) {
    if (argc < 5) { puts("usage: oneline TMIN TMAX SEED MODE"); return 1; }
    int t0 = atoi(argv[1]), t1 = atoi(argv[2]); unsigned seed = atoi(argv[3]); int mode = atoi(argv[4]); std::mt19937_64 g(seed);
    if (t0 < 2 || t1 >= MAXT || (mode == 0 && t1 > 15)) { puts("range"); return 1; }
    sgn.resize(L); for (int l = 0; l < L; l++) { sgn[l].resize((size_t)1<<l); for (auto &s : sgn[l]) s = seed ? ((g()&1) ? 1 : -1) : 1; }
    for (int h = 0; h < 2; h++) { horton = h != 0;
        for (int rho = 0; rho < (h ? 1 : 3); rho++) for (t = t0; t <= t1; t++) {
            int R = 1; while ((1<<R) <= 2*t) R++; ll cnt = 0, S[8] = {0};
            for (ll x = 0; x < (1LL<<(rho+R)); x++) for (ll a = 1LL<<rho; a < (1LL<<(rho+R)); a += 2LL<<rho) { fill(x, a); cnt++;
                if (mode == 0) by_definition(S);
                else { ll P[2][8]; chains(1, P[0]); chains(-1, P[1]); for (int i = 0; i < 8; i++) for (int j = 0; i+j < 8; j++) S[i+j] += P[0][i]*P[1][j]; } }
            printf("%d %d %d", h ? 2 : (rho&1), rho, t); for (int d = 0; d < 7; d++) printf(" %.17g", (double)S[d]/cnt); printf("\n"); } }
    return 0; }
