# Lower bound for the number of empty triangles of EVERY generic infinitesimal perturbation of the m x m grid.
#   X3 >= p m^4 ( 2 + 6 * int_0^oo M^-4 E[Phi_N(N+,N-)] dM ),  N = ceil(M-phi), N+- = ceil(M-{phi+-lam}), phi, lam uniform.
# Phi_N(x,y) = min over abstract order types of T + x A + y B: exact for N <= 9 (signotope.c), recursive bound for N >= 10.
from fractions import Fraction as Fr
import glob, math
par = {}; cnt = {}
for f in glob.glob("runs/sig/N*.txt"):
    for ln in open(f):
        w = ln.split()
        if w[0] == "N": n = int(w[1]); cnt[n] = cnt.get(n, 0) + int(w[3])
        else: par.setdefault(n, set()).add(tuple(map(int, w[1:])))
print("abstract order types:", cnt); assert cnt[9] == 112018190
print("min T:", {n: min(t[0] for t in par[n]) for n in sorted(par)})
NX = 9
def g3(N):                                      # minimum number of empty triangles of N points: exact for N <= 9 (signotope.c);
    if N <= 9: return {3:1,4:3,5:7,6:13,7:21,8:31,9:43}[N]                 # Garcia 2012: >= N^2-5N+7 for all N;
    if N < 12: return N*N-5*N+7                                            # Aichholzer et al. 2014: >= N^2-(32/7)N+22/7 for N >= 12
    return -((-(7*N*N-32*N+22))//7)
dp = {}
import os
for W, f in ((8, "runs/sig/dp8.txt"), (9, "runs/sig/dp9.txt")):
    if os.path.exists(f):
        for ln in open(f):
            N, x, y, *v = map(int, ln.split()); L = (N-W)*(N-W+1)//2
            b = max(Fr(v[t], 4) + Fr(t, 4)*L + (1-Fr(t, 4))*g3(N) for t in range(5))
            for k in ((N, x, y), (N, y, x)): dp[k] = max(dp.get(k, 0), b)
def Phi(N, x, y):
    if N < 3: return 0
    if N <= NX: return min(t + x*a + y*b for t, a, b in par[N])
    if N > 40:                                  # add points one by one: each new last point gives >= n-2 empty triangles and one open pair of span 2
        return max(Phi(40, 39, 39) + (min(x, y)-39)*38 + sum((n-2) + min(x, y) for n in range(41, N+1)), g3(N) + (N-2)*min(x, y))
    r = min(t + x*a + y*b for t, a, b in par[NX]) + sum((n-2) + min(x, y) for n in range(NX+1, N+1))
    return max(r, g3(N) + (N-2)*min(x, y), dp.get((N, x, y), 0))
def I(N0, a, b, c0, c1, c2):                    # int_a^b (c0+c1 u+c2 u^2) (N0+u)^-4 du, exact
    # u = M - N0
    d0 = c0 - c1*N0 + c2*N0*N0; d1 = c1 - 2*c2*N0; d2 = c2; A = N0+a; B = N0+b
    return d0*(Fr(1)/A**3-Fr(1)/B**3)/3 + d1*(Fr(1)/A**2-Fr(1)/B**2)/2 + d2*(Fr(1)/A-Fr(1)/B)
h = Fr(1, 2); tot = Fr(0); parts = []
for N0 in range(2, 61):
    s = Fr(0)
    for (a, b, p3) in ((Fr(0), h, (Fr(0), Fr(0), h)), (h, Fr(1), (h, Fr(-2), Fr(5, 2)))):      # p3 = u^2/2 + 2 (u-1/2)_+^2
        for e in range(8):
            e0, ep, em = e & 1, e >> 1 & 1, e >> 2 & 1; k = e0+ep+em
            P = {3: p3, 2: (-p3[0], -p3[1], 1-p3[2]), 1: (p3[0], 1+p3[1], -2+p3[2]), 0: (1-p3[0], -3-p3[1], 3-p3[2])}[k]
            s += Phi(N0+e0, N0+ep, N0+em) * I(N0, a, b, *P)
    parts.append(s); tot += s
print("contributions by N0 (x6):", [round(float(6*x), 4) for x in parts[:12]])
tail = sum((g3(N)+(N-2)*N) * (Fr(1, N**3)-Fr(1, (N+1)**3))/3 for N in range(61, 2000))          # exact, integrand >= its value at N0
exact = 2 + 6*(tot+tail); assert exact >= Fr(472, 100); print("exact rational value for Y <= 2000: %.6f >= 4.72, and 4.72 p = %.6f" % (float(exact), 4.72*3/math.pi**2))
C = float(exact) + 6*sum((g3(N)+(N-2)*N)*(1/N**3-1/(N+1)**3)/3 for N in range(2000, 20000))*(1-1e-6); p = 3/math.pi**2
print({N: float(Phi(N, N, N)/Fr(N*N)) for N in (5, 9, 10, 12, 15, 20, 25, 30, 40, 60)})
print("C >= %.6f    X3 >= %.6f n^2   (lines with 20000 or more points dropped)" % (C, C*p))
# --- table for the paper and sanity check against heuristic minima
def V3(t, ty):                                   # ty 0 = F, 1 = F', 2 = H ; [q^1] of E_t
    if t & (t-1) == 0:
        s = t.bit_length()-1; r = Fr(1)
        for mu in range(1, s): r += Fr(1, 2) if mu >= 2 and ((ty == 0 and (mu-s+1) % 2 == 0) or (ty == 1 and (mu-s) % 2 == 0)) else 1
        return r
    if t % 2 == 0: return V3(t//2, 2) if ty == 2 else V3(t//2, 0) if ty == 1 else V3(t//2, 1) + (Fr(1, 2) if t == 6 else 0)
    w = t.bit_length()-1; return 4-Fr(4, 2**w) if ty else 3-Fr(2, 2**w)+(Fr(1, 2) if t % 12 in (1, 11) else 0)
Vb = lambda t: Fr(7, 9)*V3(t, 0)+Fr(2, 9)*V3(t, 1)
def ours(N, f): return sum((N-t)*f(t) for t in range(2, N)) + N*sum((N-2**e)*Fr(2, 2**e) for e in range(1, 12) if 2**e < N)
print(" N  bound Phi_N(N,N)   new set   BV set   ratio new/bound   heuristic minimum")
for N in list(range(3, 13))+[14, 16, 20]:
    f = f"runs/sig/h_{N}.txt"; hm = open(f).read().split()[1] if os.path.exists(f) else "-"
    b = Phi(N, N, N); print("%2d  %8.2f        %8.2f  %8.2f   %.4f    %s%s" % (N, float(b), float(ours(N, Vb)), float(ours(N, lambda t: V3(t, 2))), float(ours(N, Vb)/b), hm, "" if hm == "-" or int(hm) >= b else "  VIOLATION"))
