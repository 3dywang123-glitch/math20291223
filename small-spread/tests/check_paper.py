"""Numerical checks for the paper "Many empty pentagons and hexagons in point sets of small spread".

  python check_paper.py angle        Lemma 6:  E(1-|e|_u/w)_+ <= (pi/8) w/|e|, equality at w = 4|e|/pi
  python check_paper.py packing      Lemma 8:  sum_{0<|pq|<=rho} 1/|pq| <= 8 rho at minimum distance 1
  python check_paper.py identities   Garcia's two identities, 'every 10 points give >= 2 generated 4-holes',
                                     '10 points in 2 colours contain an empty monochromatic triangle'
  python check_paper.py hereditary   L(P cap K) is contained in L(P) for random convex K, all patterns
  python check_paper.py main SEED    Theorems 4, 5 and 9 for all patterns, also with discarded points Z,
                                     and the inequality for single directions used in the proof
All orientation tests are exact (integer coordinates).
"""
import sys, math, random, itertools, bisect

def orient(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def gp(P):
    return all(orient(*t) for t in itertools.combinations(P, 3)) and len({p[0] for p in P}) == len(P)

def hull(P, idx):
    I = sorted(idx, key=lambda i: P[i]); lo = []; up = []
    for i in I:
        while len(lo) > 1 and orient(P[lo[-2]], P[lo[-1]], P[i]) <= 0: lo.pop()
        lo.append(i)
    for i in reversed(I):
        while len(up) > 1 and orient(P[up[-2]], P[up[-1]], P[i]) <= 0: up.pop()
        up.append(i)
    return lo[:-1] + up[:-1]

def holes(P, kmax=6):
    """all k-holes, 3 <= k <= kmax, as sorted index tuples; each found from its leftmost vertex"""
    n = len(P); out = {k: [] for k in range(3, kmax+1)}
    for p in range(n):
        R = [i for i in range(n) if P[i][0] > P[p][0]]
        import functools
        R.sort(key=functools.cmp_to_key(lambda i, j: -1 if orient(P[p], P[i], P[j]) > 0 else 1))
        r = len(R); nxt = [[] for _ in range(r)]
        for a in range(r):
            best = None
            for b in range(a+1, r):
                # triangle p R[a] R[b] is empty iff no R[l], a<l<b, lies on p's side of the line R[a]R[b]
                if best is None or orient(P[R[a]], P[best], P[R[b]]) > 0:
                    nxt[a].append(b); best = R[b]
        def ext(chain):
            k = len(chain) + 1
            if k >= 3: out[k].append(tuple(sorted([p] + [R[c] for c in chain])))
            if k == kmax: return
            for b in nxt[chain[-1]]:
                if len(chain) == 1 or orient(P[R[chain[-2]]], P[R[chain[-1]]], P[R[b]]) > 0:
                    ext(chain + [b])
        for a in range(r): ext([a])
    return out

def generated(P, H5):
    g3 = set(); g4 = set()
    for H in H5:
        c = hull(P, H); i = min(range(5), key=lambda t: P[c[t]]); q, q2 = c[(i+1) % 5], c[(i-1) % 5]
        g3.add(tuple(sorted(set(H) - {q, q2})))
        g4.add(tuple(sorted(set(H) - {q}))); g4.add(tuple(sorted(set(H) - {q2})))
    return sorted(g3), sorted(g4)

def mono(P, col, s):
    n = len(P); out = []
    for t in itertools.combinations(range(n), 3):
        if len({col[i] for i in t}) > 1: continue
        a, b, c = (P[i] for i in t); sg = 1 if orient(a, b, c) > 0 else -1
        cnt = 0
        for l in range(n):
            if l in t: continue
            x = P[l]
            if sg*orient(a, b, x) > 0 and sg*orient(b, c, x) > 0 and sg*orient(c, a, x) > 0:
                cnt += 1
                if cnt > s: break
        if cnt <= s: out.append(t)
    return out

def patterns(P, col2, col3):
    """name -> (g, h, members)"""
    H = holes(P); g3, g4 = generated(P, H[5])
    return {"3-holes": (3, 1, H[3]), "3-holes (10,58)": (10, 58, H[3]), "4-holes": (5, 1, H[4]), "5-holes": (10, 1, H[5]),
            "generated 3-holes": (10, 1, g3), "generated 4-holes": (10, 2, g4),
            "2 colours, empty": (10, 1, mono(P, col2, 0)), "3 colours, <=1 inside": (13, 1, mono(P, col3, 1))}

def randset(n, kind, rng):
    while True:
        S = 10**6
        if kind == "square": P = [(rng.randrange(S), rng.randrange(S)) for _ in range(n)]
        elif kind == "grid":
            m = math.ceil(math.sqrt(n)); P = [(int(S*(x + .35*(2*rng.random()-1))), int(S*(y + .35*(2*rng.random()-1)))) for x in range(m) for y in range(m)][:n]
        elif kind == "flat": P = [(S*i + rng.randrange(-S//3, S//3), rng.randrange(S)) for i in range(n)]
        elif kind == "clusters":
            C = [(rng.randrange(100*S), rng.randrange(100*S)) for _ in range(max(2, n//7))]
            P = [(C[i % len(C)][0] + rng.randrange(S), C[i % len(C)][1] + rng.randrange(S)) for i in range(n)]
        elif kind == "circle": P = [(int(S*math.cos(6.283185307*(i + .5*rng.random())/n)), int(S*math.sin(6.283185307*(i + .5*rng.random())/n))) for i in range(n)]
        if gp(P): return P

def angle():
    F = lambda t: 1 - 2/(math.pi*t) if t >= 1 else 2/math.pi*(math.asin(t) - (1 - math.sqrt(1-t*t))/t)
    worst = min((math.pi*t/8 - F(t))/t for t in (10**(i/20000) for i in range(-80000, 80001)))
    t0 = 4/math.pi
    # F itself against direct integration
    err = 0
    for t in (.05, .3, .7, .95, 1, 1.2, t0, 2, 7):
        N = 200000; v = sum(max(0, 1 - abs(math.cos(math.pi*(i+.5)/N))/t) for i in range(N))/N
        err = max(err, abs(v - F(t)))
    print("angle: min of (pi t/8 - F(t))/t over 160001 values = %.2e (must be >= 0 up to rounding), at t=4/pi: %.1e, F vs integration: %.1e" % (worst, math.pi*t0/8 - F(t0), err))
    assert worst > -1e-12 and err < 1e-5

def packing():
    rng = random.Random(3); top = 0; info = None
    sets = {"triangular lattice": [(x + .5*(y % 2), y*math.sqrt(3)/2) for x in range(41) for y in range(47)],
            "square lattice": [(float(x), float(y)) for x in range(41) for y in range(41)]}
    pts = []; tries = 0                                                 # random sequential packing
    while tries < 20000:
        q = (rng.uniform(0, 30), rng.uniform(0, 30)); tries += 1
        if all((q[0]-a)**2 + (q[1]-b)**2 >= 1 for a, b in pts): pts.append(q)
    sets["random packing"] = pts
    for name, Q in sets.items():
        cx = sum(q[0] for q in Q)/len(Q); cy = sum(q[1] for q in Q)/len(Q)
        for p in sorted(Q, key=lambda q: math.hypot(q[0]-cx, q[1]-cy))[:12]:
            d = sorted(math.dist(p, q) for q in Q if q != p); s = 0
            for r in d:
                if r > 18: break
                s += 1/max(r, 1.0)
                if s/(8*r) > top: top = s/(8*r); info = (name, r)
    print("packing: largest value of sum/(8 rho) = %.4f at %s, rho = %.3f (must be <= 1)" % (top, info[0], info[1])); assert top <= 1

def identities():
    rng = random.Random(11); bad = 0; cnt = 0; min4 = 99; nomono = 0
    for n in (5, 6, 7, 8, 9, 10, 10, 10, 11, 12, 14, 16, 18):
        for rep in range(25):
            P = randset(n, rng.choice(["square", "grid", "flat", "circle", "clusters"]), rng)
            H = holes(P); g3, g4 = generated(P, H[5]); v = len(hull(P, range(n)))
            if len(H[3]) != n*n - 5*n + v + 4 + len(g3): bad += 1
            if 2*len(H[4]) != n*n - 7*n + 2*v + 6 + 2*len(g4): bad += 1
            if n >= 10: min4 = min(min4, len(g4))
            if n == 10:
                for _ in range(20):
                    col = [rng.randrange(2) for _ in range(n)]
                    if not mono(P, col, 0): nomono += 1
            cnt += 1
    # brute-force control of the hole enumeration itself
    for rep in range(10):
        P = randset(11, "square", rng); H = holes(P)
        for k in (3, 4, 5, 6):
            B = []
            for t in itertools.combinations(range(11), k):
                c = hull(P, t)
                if len(c) == k and not any(all(orient(P[c[i]], P[c[(i+1) % k]], P[l]) > 0 for i in range(k)) for l in range(11) if l not in t): B.append(t)
            if sorted(H[k]) != B: bad += 1
    print("identities: %d sets, %d failures; fewest generated 4-holes for n>=10: %d (must be >= 2); 2-coloured 10-sets without empty monochromatic triangle: %d" % (cnt, bad, min4, nomono))
    assert bad == 0 and min4 >= 2 and nomono == 0

def hereditary():
    rng = random.Random(5); bad = 0; tests = 0
    for rep in range(24):
        n = 20; P = randset(n, ["square", "grid", "flat", "clusters"][rep % 4], rng); c2 = [rng.randrange(2) for _ in P]; c3 = [rng.randrange(3) for _ in P]
        big = {k: set(v[2]) for k, v in patterns(P, c2, c3).items()}
        for r in range(6):
            if r % 2:                                                   # disc
                c = rng.choice(P); R = rng.choice([math.dist(c, q) for q in P if q != c]); I = [i for i in range(n) if math.dist(P[i], c) <= R]
            else:                                                       # intersection of three half-planes
                I = list(range(n))
                for _ in range(3):
                    a, b = rng.sample(range(n), 2); J = [i for i in I if orient(P[a], P[b], P[i]) >= 0]
                    if len(J) >= 6: I = J
            sub = patterns([P[i] for i in I], [c2[i] for i in I], [c3[i] for i in I])
            for k, v in sub.items():
                tests += 1
                if not {tuple(I[j] for j in L) for L in v[2]} <= big[k]: bad += 1
    print("hereditary: %d inclusions tested, %d failures" % (tests, bad)); assert bad == 0

def main(seed):
    rng = random.Random(seed); res = {}
    dirs = 0; dbad = 0; bad = 0
    for kind in ("grid", "square", "flat", "clusters", "circle"):
        n = 42 if kind != "circle" else 26
        P = randset(n, kind, rng)
        for col2, col3 in (([rng.randrange(2) for _ in P], [rng.randrange(3) for _ in P]), ([(p[0] > P[0][0]) ^ (p[1] > P[0][1]) for p in P], [i % 3 for i in range(n)])):
            pat = patterns(P, col2, col3)
            dist = [[math.dist(p, q) for q in P] for p in P]
            for name, (g, h, M) in pat.items():
                m = n//g; far = {}
                for L in M: far[L] = max((dist[i][j], i, j) for i, j in itertools.combinations(L, 2))
                D = max(map(max, dist)); S = sum(D/far[L][0] for L in M)
                if m >= 1:
                    q = S/(2*h/math.pi*m*m); res[name] = min(res.get(name, (1e99,)), (q, kind)); bad += q < 1
                # Theorem 5 for all rho, with and without discarded points
                for z in (0, 1, 2):
                    if z >= m: continue
                    Z = set(rng.sample(range(n), z)); Q = [i for i in range(n) if i not in Z]
                    DQ = max(dist[i][j] for i in Q for j in Q); A = 2*(m-z)**2/(math.pi*DQ)
                    short = sorted(dist[i][j] for i, j in itertools.combinations(Q, 2)); dm = sorted(far[L][0] for L in M if not Z & set(L))
                    E = 0
                    for t in range(len(short)):
                        # on [short[t-1], short[t]) the number of short pairs and E_rho are constant; the worst rho is the right end
                        N = len(dm) - bisect.bisect_right(dm, short[t-1] if t else 0.0)
                        rhs = h*short[t]*(A - E)
                        if N < rhs*(1 - 1e-9): bad += 1
                        E += 1/short[t]
                    # single directions: the inequality before taking expectations
                    for _ in range(6):
                        th = rng.uniform(0, math.pi); u = (math.cos(th), math.sin(th)); pr = [p[0]*u[0] + p[1]*u[1] for p in P]
                        order = sorted(range(n), key=pr.__getitem__); w = rng.choice([.5, 1, 2, 5])*DQ/(m-z); rho = rng.choice([0, .05, .2, .5])*DQ
                        f = lambda x: max(0.0, 1 - x/w); lhs = 0; widths = 0; used = set(); ok = True
                        for b in range(m):
                            B = order[b*g:(b+1)*g]; Bs = set(B)
                            if Bs & Z: continue
                            wi = pr[B[-1]] - pr[B[0]]; widths += wi; lhs += f(wi)
                            inside = [L for L in M if set(L) <= Bs]
                            if len(inside) < h: ok = False
                        rhs = sum(f(abs(pr[far[L][1]] - pr[far[L][2]])) for L in M if far[L][0] > rho and not Z & set(L)) + h*sum(f(abs(pr[i]-pr[j])) for i, j in itertools.combinations(Q, 2) if dist[i][j] <= rho)
                        dirs += 1
                        if not ok or widths > DQ*(1+1e-9) or lhs < m - z - DQ/w - 1e-9 or h*lhs > rhs + 1e-9: dbad += 1
                # Theorem 9
                sp = D/min(dist[i][j] for i in range(n) for j in range(i))
                if len(M) < h*m**4/(4*math.pi**2*n*sp*sp): bad += 1
    print("main seed %d: %d failures of Theorems 4, 5, 9; %d single directions, %d failures" % (seed, bad, dirs, dbad))
    print("   smallest ratio (left side)/(right side) in Theorem 4: " + "; ".join("%s %.3g (%s)" % (k, v[0], v[1]) for k, v in sorted(res.items())))
    assert bad == 0 and dbad == 0

if __name__ == "__main__":
    a = sys.argv[1]
    {"angle": angle, "packing": packing, "identities": identities, "hereditary": hereditary}.get(a, lambda: main(int(sys.argv[2])))()
