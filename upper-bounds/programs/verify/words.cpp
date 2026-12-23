// words.cpp -- second enumeration of all signotopes of rank 3 on N elements (Section 9 of the paper).
// Signotopes correspond to the commutation classes of reduced words of the reverse permutation: read the pairs in the
// order in which they are exchanged and put sigma(i,j,k) = 1 iff the pair ij comes before the pair jk.
// Every class is generated exactly once, through its lexicographically smallest word.
//
//   words N [threads]      prints the number of signotopes and all triples (T,A,B) that occur, for 3 <= N <= 9
//
// T: empty triangles; A, B: pairs with at least one point between them, all of these points on one side / on the other.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>
struct Search {
    int N, len, part, parts; int perm[12], when[12][12], word[64]; long long total = 0, node = 0; std::vector<unsigned char> seen;
    Search(int n, int p, int ps) : N(n), len(n*(n-1)/2), part(p), parts(ps), seen(256*64*64, 0) { for (int i = 0; i < N; i++) perm[i] = i; }
    void leaf() {
        total++; bool s[12][12][12];                                  // s[i][j][k]: is j on side 1 of the pair ik?
        for (int i = 0; i < N; i++) for (int j = i+1; j < N; j++) for (int k = j+1; k < N; k++) s[i][j][k] = when[i][j] < when[j][k];
        int T = 0, A = 0, B = 0;
        for (int i = 0; i < N; i++) for (int j = i+2; j < N; j++) {
            int ones = 0; for (int k = i+1; k < j; k++) ones += s[i][k][j];
            A += ones == 0; B += ones == j-i-1;
            for (int k = i+1; k < j; k++) {                           // is the triangle i k j empty?
                bool a = s[i][k][j], empty = true;
                for (int l = i+1; l < k && empty; l++) if (s[i][l][j] == a && s[i][l][k] != a) empty = false;
                for (int l = k+1; l < j && empty; l++) if (s[i][l][j] == a && s[k][l][j] != a) empty = false;
                T += empty; } }
        if (T > 255 || A > 63 || B > 63) { fprintf(stderr, "range\n"); exit(2); }
        seen[(T*64+A)*64+B] = 1; }
    void go(int d) {
        if (d == len) { leaf(); return; }
        if (d == 12 && parts > 1 && node++ % parts != part) return;
        for (int p = 0; p+1 < N; p++) { int a = perm[p], b = perm[p+1]; if (a > b) continue;
            bool smallest = true;                                     // moving p to the front of its commutation class must not help
            for (int e = d-1; e >= 0; e--) { int q = word[e]; if (q >= p-1 && q <= p+1) break; if (q > p) { smallest = false; break; } }
            if (!smallest) continue;
            word[d] = p; when[a][b] = d; perm[p] = b; perm[p+1] = a; go(d+1); perm[p] = a; perm[p+1] = b; } }
};
int main(int argc, char **argv) {
    if (argc < 2) { puts("usage: words N [threads]"); return 1; }
    int N = atoi(argv[1]), th = argc > 2 ? atoi(argv[2]) : 8; if (N < 3 || N > 9) return 1;
    int parts = N*(N-1)/2 > 12 ? th : 1; std::vector<Search> S; for (int i = 0; i < parts; i++) S.emplace_back(N, i, parts);
    std::vector<std::thread> T; for (auto &x : S) T.emplace_back([&x] { x.go(0); }); for (auto &t : T) t.join();
    long long total = 0; for (auto &x : S) total += x.total;
    printf("N %d count %lld\n", N, total);
    for (int i = 0; i < 256*64*64; i++) { bool any = false; for (auto &x : S) any |= x.seen[i] != 0; if (any) printf("%d %d %d\n", i/4096, i/64%64, i%64); }
    return 0; }
