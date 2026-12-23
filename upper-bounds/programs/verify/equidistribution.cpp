// equidistribution.cpp -- numerical tests of Lemma 7 (mode 1) and Lemma 15 (mode 2) of the paper for finite m.
//
//   equidistribution 1 m      counts of the pairs and triples in Lemma 7, divided by p m^4, and their residues modulo 4
//   equidistribution 2 m      both sides of Lemma 15 for four test functions Phi_N(x,y)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <map>
#include <vector>
#include <numeric>
#include <algorithm>
typedef long long ll;
static const double p = 3/(3.14159265358979323846*3.14159265358979323846);
static ll egcd(ll a, ll b, ll &x, ll &y) { if (!b) { x = 1; y = 0; return a; } ll x1, y1, g = egcd(b, a%b, x1, y1); x = y1; y = x1-(a/b)*y1; return g; }
static ll width(ll m, std::vector<ll> z) { ll lo = 0, hi = m-1; for (ll s : z) { lo = std::max(lo, -s); hi = std::min(hi, m-1-s); } return hi < lo ? 0 : hi-lo+1; }   // number of x with x, x+s in [0,m-1]
static void partner(ll a, ll b, ll &u1, ll &u2) { ll X, Y; egcd(a, llabs(b), X, Y); if (b < 0) Y = -Y; u1 = -Y; u2 = X; }      // a u2 - b u1 = 1
int main(int argc, char **argv) {
    if (argc < 3) { puts("usage: equidistribution 1|2 m"); return 1; }
    int mode = atoi(argv[1]); ll m = atoll(argv[2]); double m4 = pow((double)m, 4);
    if (mode == 1) {
        for (ll t = 1; t <= 5; t++) { double s = 0;
            for (ll a = 1; t*a < m; a++) for (ll b = -(m-1)/t; t*b < m; b++) if (std::gcd(a, llabs(b)) == 1) s += (double)(m-t*a)*(m-t*llabs(b));
            printf("(a) t=%lld: t^2 count/(p m^4) = %.5f, limit 1\n", t, s*t*t/(p*m4)); }
        int tests[][2] = {{1,0},{0,1},{1,1},{2,1},{1,2},{2,2},{4,1},{3,2}};
        for (auto &q : tests) { ll s = q[0], s2 = q[1], M = std::max(s, s2); double tot = 0; std::map<int, double> cls;
            for (ll a = 1; a*M < m; a++) for (ll b = -(m-1)/M; b*M < m; b++) { if (std::gcd(a, llabs(b)) != 1) continue; ll u1, u2; partner(a, b, u1, u2);
                ll k0 = -(m+llabs(u1))/a-2, k1 = (m+llabs(u1))/a+2;
                for (ll k = k0; k <= k1; k++) { ll A = u1+k*a, B = u2+k*b; ll wx = width(m, {0, s*a, A, A+s2*a}); if (!wx) continue; ll wy = width(m, {0, s*b, B, B+s2*b}); if (!wy) continue;
                    double w = (double)wx*wy; tot += w; cls[(int)((a&3)*64+((b&3)*16)+((A&3)*4)+(B&3))] += w; } }
            double om = (3.0*M-std::min(s, s2))/((double)M*M), mn = 1e300, mx = 0; for (auto &e : cls) { mn = std::min(mn, e.second); mx = std::max(mx, e.second); }
            printf("(b) s=%lld s'=%lld: count/(p m^4) = %.5f, limit %.5f; %zu classes modulo 4, smallest/mean %.4f, largest/mean %.4f\n", s, s2, tot/(p*m4), om, cls.size(), mn/(tot/cls.size()), mx/(tot/cls.size())); }
        double tc = 0; for (ll a = 1; 2*a < m; a++) for (ll b = -(m-1)/2; 2*b < m; b++) { if (std::gcd(a, llabs(b)) != 1) continue; ll u1, u2; partner(a, b, u1, u2);
            for (ll k = -(m+llabs(u1))/a-2; k <= (m+llabs(u1))/a+2; k++) { ll A = u1+k*a, B = u2+k*b; if (A <= -1) tc += (double)width(m, {0, 2*a, 2*A})*width(m, {0, 2*b, 2*B}); } }
        printf("(c) count/(p m^4) = %.5f, limit 0.25\n", tc/(p*m4)); return 0; }
    auto phi = [](int w, ll N, ll x, ll y)->double { if (N < 3) return 0; if (w == 0) return 1; if (w == 1) return N >= 5 ? (double)x : 0;
        if (w == 2) return (double)x*y/((double)N*N)*(x > y ? 2 : 1); return N == 4 && x == 5 && y == 4 ? 1 : 0; };
    double S[4] = {0};
    for (ll a = 1; 2*a < m; a++) for (ll b = -(m-1)/2; 2*b < m; b++) { if (std::gcd(a, llabs(b)) != 1) continue; ll u1, u2; partner(a, b, u1, u2);
        auto floordiv = [](ll x, ll y) { ll q = x/y; return x % y != 0 && ((x < 0) != (y < 0)) ? q-1 : q; };
        auto number = [&](ll x, ll y)->ll {                            // number of integers i with (x+ia, y+ib) in the grid
            ll lo = -floordiv(x, a), hi = floordiv(m-1-x, a);
            if (b > 0) { lo = std::max(lo, -floordiv(y, b)); hi = std::min(hi, floordiv(m-1-y, b)); }
            else if (b < 0) { lo = std::max(lo, -floordiv(m-1-y, -b)); hi = std::min(hi, floordiv(y, -b)); }
            else if (y < 0 || y >= m) return 0;
            return hi < lo ? 0 : hi-lo+1; };
        for (ll x = 0; x < m; x++) for (ll y = 0; y < m; y++) { if (x-a >= 0 && y-b >= 0 && y-b < m) continue;                    // (x,y) is the first point of its line
            if (x+2*a >= m || y+2*b < 0 || y+2*b >= m) continue; ll N = number(x, y), Np = number(x+u1, y+u2), Nm = number(x-u1, y-u2);
            for (int w = 0; w < 4; w++) S[w] += phi(w, N, Np, Nm); } }
    double I[4] = {0};                                                 // the integral, with the joint distribution given after Lemma 15
    for (ll n0 = 2; n0 < 4000; n0++) { int G = n0 < 50 ? 400 : 8;
        for (int g = 0; g < G; g++) { double u = (g+.5)/G, Y = n0+u, p3 = u*u/2+2*pow(std::max(0.0, u-.5), 2), p2 = u*u-p3, p1 = u-2*u*u+p3, p0 = 1-3*u+3*u*u-p3, P[4] = {p0, p1, p2, p3};
            for (int e = 0; e < 8; e++) for (int w = 0; w < 4; w++) I[w] += P[(e&1)+((e>>1)&1)+(e>>2)]*phi(w, n0+(e&1), n0+((e>>1)&1), n0+(e>>2))/pow(Y, 4)/G; } }
    const char *name[4] = {"Phi = 1 for N >= 3", "Phi = x for N >= 5", "Phi = xy/N^2, doubled for x > y", "Phi = 1 for (N,x,y) = (4,5,4)"};
    for (int w = 0; w < 4; w++) printf("%-34s sum/m^4 = %.6f, 6p integral = %.6f\n", name[w], S[w]/m4, 6*p*I[w]);
    return 0; }
