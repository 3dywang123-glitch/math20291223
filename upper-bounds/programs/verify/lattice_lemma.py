# Lemma 6 for all sets S of 3, 4 or 5 points of the grid {0,...,4}^2 whose convex hull has no interior lattice point.
#   python lattice_lemma.py
import itertools, math
N = 5; G = [(x, y) for x in range(N) for y in range(N)]
def det(a, b, c): return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
def hull(P):
    P = sorted(P); lo = []; up = []
    for p in P:
        while len(lo) > 1 and det(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(up) > 1 and det(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
cnt = {"line": 0, "two lines": 0, "triangle": 0, "interior point": 0}
for k in (3, 4, 5):
    for S in itertools.combinations(G, k):
        H = hull(S)
        if len(H) == 2: cnt["line"] += 1; continue
        e = [(H[i-1], H[i]) for i in range(len(H))]
        area2 = sum(a[0]*b[1]-a[1]*b[0] for a, b in e); bd = sum(math.gcd(b[0]-a[0], b[1]-a[1]) for a, b in e)
        if area2-bd+2 != 0: cnt["interior point"] += 1; continue                                   # Pick: 2 I = 2 area - B + 2
        two = False
        for a, b in itertools.combinations(S, 2):
            g = math.gcd(b[0]-a[0], b[1]-a[1]); dx, dy = (b[0]-a[0])//g, (b[1]-a[1])//g
            v = {dx*(c[1]-a[1])-dy*(c[0]-a[0]) for c in S}
            if v <= {0, 1} or v <= {0, -1}: two = True; break
        if two: cnt["two lines"] += 1; continue
        assert len(H) == 3 and all(math.gcd(b[0]-a[0], b[1]-a[1]) == 2 for a, b in e), S
        cnt["triangle"] += 1
print("Lemma 6 holds for all these sets:", cnt)
