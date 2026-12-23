# The sets P_m from their definition, with exact integer coordinates.  Needs numpy.
#   python sets.py M SEED KIND      KIND = F (the paper) or H (Horton's perturbation); SEED 0: tau_l(i) = (-1)^(l-th digit)
# Prints X_3, ..., X_8, checks the relations (20) and that non-collinear lattice triples keep their orientation.
# For M <= 9 every single hole is listed and classified as in Lemma 6.
import sys, random, itertools, math, functools
import numpy as np
m, seed, kind = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rng = random.Random(seed); L = 6                  # levels 0..5, enough for m <= 64
sgn = [[1 if seed == 0 else rng.choice((1, -1)) for _ in range(1 << l)] for l in range(L)]
def tau(l, i): return sgn[l][i % (1 << l)] * (-1) ** ((i >> l) & 1)
D = 14                                            # delta = 2^-14
def f(x):                                         # the function F_tau or H_tau, multiplied by a power of 1/delta
    if kind == 'F': return sum((2*tau(2*j, x) + tau(2*j+1, x)) << (D*(L//2-1-j)) for j in range(L//2))
    return sum(tau(l, x) << (D*(L-1-l)) for l in range(L))
J = D*(L-1)
E1, E2 = J+60, 2*J+200                            # eps = 2^-60 and eps' much smaller, relative to the size of f
pts = [((x << (E2+J)) + f(y), (y << (E2+J)) + (f(x) << (E2-E1))) for x in range(m) for y in range(m)]
lat = [(x, y) for x in range(m) for y in range(m)]
n = len(pts); O = np.zeros((n, n, n), dtype=np.int8)
def det(a, b, c): return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
for i in range(n):
    for j in range(i+1, n):
        for k in range(j+1, n):
            d = det(pts[i], pts[j], pts[k]); assert d != 0; s = 1 if d > 0 else -1
            dl = det(lat[i], lat[j], lat[k]); assert dl == 0 or (dl > 0) == (d > 0)
            O[i,j,k] = O[j,k,i] = O[k,i,j] = s; O[j,i,k] = O[i,k,j] = O[k,j,i] = -s
X = [0]*9; holes = []
for p in range(n):                                # holes whose first point is p; the others sorted by angle around p
    q = sorted(range(p+1, n), key=functools.cmp_to_key(lambda a, b: -int(O[p, a, b]))); r = len(q)
    if r < 2: continue
    Q = np.array(q); S = O[np.ix_(Q, Q, Q)]
    emp = np.zeros((r, r), bool)                  # emp[i,j]: the triangle p q_i q_j is empty
    for i in range(r-1):
        ins = np.triu(np.ones((r, r), bool), 1).T & (S[i] > 0); ins[:, :i+1] = False
        e = ~ins.any(axis=1); e[:i+1] = False; emp[i] = e
    F = np.zeros((9, r, r), dtype=np.int64); F[3] = emp
    for j in range(r):
        for i in np.nonzero(emp[:, j])[0]:
            h = np.nonzero(emp[:, i])[0]; h = h[S[h, i, j] > 0]
            for k in range(4, 9): F[k, i, j] = F[k-1][h, i].sum()
    for k in range(3, 9): X[k] += int(F[k].sum())
    if m <= 9:
        def extend(c):
            holes.append((p,) + tuple(q[a] for a in c))
            for j in np.nonzero(emp[c[-1]])[0]:
                if S[c[-2], c[-1], j] > 0: extend(c + (int(j),))
        for i in range(r):
            for j in np.nonzero(emp[i])[0]: extend((i, int(j)))
hull = sum(1 for p in range(n) if any(np.count_nonzero(O[p, a]) == n-2 and abs(int(O[p, a].sum())) == n-2 for a in range(n) if a != p))
N2 = n*(n-1)//2
assert sum((-1)**(k+1)*X[k] for k in range(3, 9)) == N2-n+1
assert sum((-1)**(k+1)*k*X[k] for k in range(3, 9)) == 2*N2-hull
print(f"{kind} m={m} seed={seed}: X3..X8 = {X[3:9]}, the relations (20) hold, {hull} points on the boundary of the convex hull")
if holes:
    assert len(holes) == sum(X[3:9]); cl = {}
    for h in holes:
        P = [lat[i] for i in h]; k = len(P)
        if all(det(P[0], P[1], c) == 0 for c in P): t = 1
        else:
            t = 0
            for a, b in itertools.combinations(range(k), 2):       # two consecutive lattice lines?
                dx, dy = P[b][0]-P[a][0], P[b][1]-P[a][1]; g = math.gcd(dx, dy); dx //= g; dy //= g
                v = {dx*(c[1]-P[a][1]) - dy*(c[0]-P[a][0]) for c in P}
                if v in ({0, 1}, {0, -1}): t = 2
            if t == 0:                                              # the triangle of Lemma 6
                hu = [c for i, c in enumerate(P) if det(P[i-1], c, P[(i+1) % k]) != 0]
                assert len(hu) == 3 and all(math.gcd(hu[i][0]-hu[i-1][0], hu[i][1]-hu[i-1][1]) == 2 for i in range(3)) and abs(det(*hu)) == 4; t = 3
        cl[t, k] = cl.get((t, k), 0) + 1
    print("   numbers of one-, two- and three-line k-holes, k = 3, 4, 5, 6:", {t: [cl.get((t, k), 0) for k in range(3, 7)] for t in (1, 2, 3)})
