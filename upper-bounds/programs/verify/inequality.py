# Inequality (21) of the paper in the exact finite form
#   X_3(Q) >= #(lattice triangles of area 1/2) + sum over the non-vertical lines (T + N+ A + N- B),
# and X_5(Q) >= X_3(Q) - n^2, for P_m and for random small perturbations.  Needs numpy.
#   python inequality.py M SEED KIND       KIND = F, H (as in sets.py) or R (random perturbation); M = 7 takes a few seconds
import sys, random, math
import numpy as np
m, seed, kind = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rng = random.Random(seed); B = 1 << 40
lat = [(x, y) for x in range(m) for y in range(m)]; idx = {p: i for i, p in enumerate(lat)}
if kind == 'R': pts = [(x*B*20*m + rng.randrange(-B, B), y*B*20*m + rng.randrange(-B, B)) for x, y in lat]      # every coordinate moves by less than 1/(20 m)
else:
    L = 6; sgn = [[rng.choice((1, -1)) for _ in range(1 << l)] for l in range(L)]
    tau = lambda l, i: sgn[l][i % (1 << l)] * (-1) ** ((i >> l) & 1)
    f = (lambda x: sum((2*tau(2*j, x) + tau(2*j+1, x)) << (14*(2-j)) for j in range(3))) if kind == 'F' else (lambda x: sum(tau(l, x) << (14*(5-l)) for l in range(6)))
    pts = [((x << 600) + f(y), (y << 600) + (f(x) << 250)) for x, y in lat]
n = len(pts)
def det(a, b, c): return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
O = np.zeros((n, n, n), dtype=np.int8)
for i in range(n):
    for j in range(i+1, n):
        for k in range(j+1, n):
            d = det(pts[i], pts[j], pts[k]); dl = det(lat[i], lat[j], lat[k]); assert d and (dl == 0 or (dl > 0) == (d > 0)); s = 1 if d > 0 else -1
            O[i,j,k] = O[j,k,i] = O[k,i,j] = s; O[j,i,k] = O[i,k,j] = O[k,j,i] = -s
def empty(c):                                     # no point of the set inside the convex polygon with the vertices c (counterclockwise)
    a = np.ones(n, bool)
    for i in range(len(c)): a &= O[c[i-1], c[i]] > 0
    return not a.any()
tri = [(i, j, k) if O[i,j,k] > 0 else (i, k, j) for i in range(n) for j in range(i+1, n) for k in range(j+1, n)]
E = {frozenset(t) for t in tri if empty(t)}; X3 = len(E)
half = sum(abs(det(lat[i], lat[j], lat[k])) == 1 for i, j, k in tri)
assert all(frozenset(t) in E for t in tri if abs(det(*(lat[i] for i in t))) == 1)
X5 = 0                                            # pentagons with first vertex a, vertices in counterclockwise order
for a in range(n):
    nb = [(b, c) for b in range(a+1, n) for c in range(a+1, n) if b != c and O[a,b,c] > 0 and frozenset((a, b, c)) in E]
    nxt = {}
    for b, c in nb: nxt.setdefault(b, []).append(c)
    for b, c in nb:
        for d in nxt.get(c, []):
            if O[b,c,d] > 0:
                X5 += sum(1 for e in nxt.get(d, []) if O[c,d,e] > 0)
total = 0
for a in range(1, m):
    for b in range(-m+1, m):
        if math.gcd(a, b) != 1: continue
        for P in lat:
            if (P[0]-a, P[1]-b) in idx: continue
            line = []; q = P
            while q in idx: line.append(idx[q]); q = (q[0]+a, q[1]+b)
            N = len(line)
            if N < 3: continue
            c0 = a*P[1]-b*P[0]; Np = sum(a*y-b*x == c0+1 for x, y in lat); Nm = sum(a*y-b*x == c0-1 for x, y in lat)
            above = lambda i, k, j: O[line[i], line[j], line[k]] > 0
            A = sum(all(not above(i, k, j) for k in range(i+1, j)) for i in range(N) for j in range(i+2, N))
            Bd = sum(all(above(i, k, j) for k in range(i+1, j)) for i in range(N) for j in range(i+2, N))
            T = sum(frozenset((line[i], line[j], line[k])) in E for i in range(N) for j in range(i+1, N) for k in range(j+1, N))
            total += T + Np*A + Nm*Bd
print(f"{kind} m={m} seed={seed}: X3 = {X3}, triangles of area 1/2: {half}, sum over the lines {total}, difference {X3-half-total}; X5 = {X5}, X3-n^2 = {X3-n*n}")
assert X3 >= half+total and X5 >= X3-n*n
