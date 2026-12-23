// windows.cpp -- second program for the lower bound (c) in Section 9 of the paper.
// The signotopes on W consecutive points (the windows) are generated through commutation classes of reduced words, see
// words.cpp.  States of the dynamic programme: signotopes on W-1 points; transitions: windows.
//
//   windows W N0 N1 [threads]
//
// prints, for N0 <= N <= N1 and N-1 <= y <= x <= N+1, the minima of theta T_W + x A_W + y B_W for theta = 0, 1/4, ..., 1,
// multiplied by 4.  W = 8 takes a few seconds, W = 9 needs 2 GB of memory and about two minutes.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <thread>
#include <atomic>
typedef uint64_t u64;
struct Gen {
    int N, len, part, parts; long long node; int perm[10], when[10][10], word[40];
    template<class F> void go(int d, F &f) {
        if (d == len) { f(*this); return; }
        if (d == 12 && parts > 1 && node++ % parts != part) return;
        for (int p = 0; p+1 < N; p++) { int a = perm[p], b = perm[p+1]; if (a > b) continue; bool smallest = true;
            for (int e = d-1; e >= 0; e--) { int q = word[e]; if (q >= p-1 && q <= p+1) break; if (q > p) { smallest = false; break; } }
            if (!smallest) continue;
            word[d] = p; when[a][b] = d; perm[p] = b; perm[p+1] = a; go(d+1, f); perm[p] = a; perm[p+1] = b; } }
    template<class F> void run(int n, int pt, int pts, F &f) { N = n; len = n*(n-1)/2; part = pt; parts = pts; node = 0; for (int i = 0; i < n; i++) perm[i] = i; go(0, f); }
    bool s(int i, int j, int k) const { return when[i][j] < when[j][k]; }
    u64 key(int o, int n) const { u64 r = 0; for (int i = 0; i < n; i++) for (int j = i+1; j < n; j++) for (int k = j+1; k < n; k++) r = r<<1 | (u64)s(i+o, j+o, k+o); return r; }
    void pair(int i, int j, int &T, int &A, int &B) const {           // contributions of the pair ij and of the triangles with first vertex i and last vertex j
        int ones = 0; for (int k = i+1; k < j; k++) ones += s(i, k, j);
        if (j-i > 1) { A += ones == 0; B += ones == j-i-1; }
        for (int k = i+1; k < j; k++) { bool a = s(i, k, j), empty = true;
            for (int l = i+1; l < j && empty; l++) if (l != k && s(i, l, j) == a && (l < k ? s(i, l, k) : s(k, l, j)) != a) empty = false;
            T += empty; } } };
struct Window { uint32_t p, q; unsigned char T, A, B; };
int main(int argc, char **argv) {
    if (argc < 4) { puts("usage: windows W N0 N1 [threads]"); return 1; }
    int W = atoi(argv[1]), N0 = atoi(argv[2]), N1 = atoi(argv[3]), P = argc > 4 ? atoi(argv[4]) : 12;
    std::vector<u64> K; Gen g; auto f0 = [&](Gen &h) { K.push_back(h.key(0, W-1)); }; g.run(W-1, 0, 1, f0); std::sort(K.begin(), K.end()); size_t S = K.size();
    auto id = [&](u64 k) { return (uint32_t)(std::lower_bound(K.begin(), K.end(), k) - K.begin()); };
    std::vector<unsigned char> IT(S), IA(S), IB(S);
    auto f1 = [&](Gen &h) { int T = 0, A = 0, B = 0; for (int i = 0; i < W-1; i++) for (int j = i+2; j < W-1; j++) h.pair(i, j, T, A, B);
        uint32_t s = id(h.key(0, W-1)); IT[s] = (unsigned char)T; IA[s] = (unsigned char)A; IB[s] = (unsigned char)B; };
    g.run(W-1, 0, 1, f1);
    std::vector<std::vector<Window>> w(P);
    { std::vector<std::thread> th; for (int t = 0; t < P; t++) th.emplace_back([&, t] { Gen h;
        auto f2 = [&](Gen &x) { int T = 0, A = 0, B = 0; for (int i = 0; i+2 < W; i++) x.pair(i, W-1, T, A, B);
            w[t].push_back({id(x.key(0, W-1)), id(x.key(1, W-1)), (unsigned char)T, (unsigned char)A, (unsigned char)B}); };
        h.run(W, t, P, f2); w[t].shrink_to_fit(); }); for (auto &x : th) x.join(); }
    size_t tot = 0; for (auto &x : w) tot += x.size(); fprintf(stderr, "states %zu windows %zu\n", S, tot);
    struct Job { int N, x, y; int r[5]; }; std::vector<Job> J;
    for (int N = N1; N >= N0; N--) for (int x = N-1; x <= N+1; x++) for (int y = N-1; y <= x; y++) J.push_back({N, x, y, {0}});
    std::atomic<int> next(0); std::vector<std::thread> th;
    for (int t = 0; t < P; t++) th.emplace_back([&] { std::vector<int> f(S*5), h(S*5);
        for (;;) { int j = next++; if (j >= (int)J.size()) return; Job &q = J[j];
            for (size_t s = 0; s < S; s++) for (int k = 0; k < 5; k++) f[5*s+k] = k*IT[s] + 4*(q.x*IA[s] + q.y*IB[s]);
            for (int n = W; n <= q.N; n++) { std::fill(h.begin(), h.end(), 1<<30);
                for (auto &part : w) for (auto &z : part) { const int *a = &f[5*(size_t)z.p]; int *b = &h[5*(size_t)z.q]; int e = 4*(q.x*z.A + q.y*z.B);
                    for (int k = 0; k < 5; k++) { int v = a[k] + e + k*z.T; if (v < b[k]) b[k] = v; } }
                std::swap(f, h); }
            for (int k = 0; k < 5; k++) { int m = 1<<30; for (size_t s = 0; s < S; s++) m = std::min(m, f[5*s+k]); q.r[k] = m; } } });
    for (auto &x : th) x.join();
    std::sort(J.begin(), J.end(), [](const Job &a, const Job &b) { return a.N != b.N ? a.N < b.N : a.x != b.x ? a.x < b.x : a.y < b.y; });
    for (auto &q : J) printf("%d %d %d  %d %d %d %d %d\n", q.N, q.x, q.y, q.r[0], q.r[1], q.r[2], q.r[3], q.r[4]);
    return 0; }
