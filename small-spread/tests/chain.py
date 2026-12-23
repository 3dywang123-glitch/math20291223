# Third check of Theorems 4 and 5: every link of the chain of inequalities, averaged EXACTLY over all directions.
# Between two consecutive critical directions (those orthogonal to a segment pq) the order of the projections is constant,
# so the strips are bounded by fixed pairs of points and the averages have closed forms. No sampling of directions.
#
#   python chain.py example          the 25 points of Figure 1 (4-holes, g = 5), one direction in detail, then all
#   python chain.py random SEED      random sets, 3-, 4-, 5-holes, with and without discarded points Z
#   python chain.py six SEED         6-holes, g = 30, n = 60
#
# Two proofs are checked:
#   (F) the proof in the paper, weight f(x) = (1 - x/w)_+ , average of f(|e|_u) at most (pi/8) w/|e|
#   (T) the short proof with a threshold, weight 1[x <= w], average at most w/|e|
import sys, math, random, itertools
sys.stdout.reconfigure(encoding="utf-8")
from holes import holes, sample, dist, diam, longest
PI = math.pi

def F(t):
    """average of (1-|cos|/t)_+ ; Lemma 6 says F(t) <= pi t/8"""
    return 1-2/(PI*t) if t >= 1 else 2/PI*(math.asin(t)-(1-math.sqrt(1-t*t))/t)
def T(t):
    """probability that |cos| <= t ; at most t"""
    return 1.0 if t >= 1 else 2/PI*math.asin(t)

def strips(P, g, Z, th):
    u = (math.cos(th), math.sin(th)); pr = [p[0]*u[0]+p[1]*u[1] for p in P]
    o = sorted(range(len(P)), key=pr.__getitem__); m = len(P)//g
    return [b for b in (o[i*g:(i+1)*g] for i in range(m)) if not Z.intersection(b)], pr

def average_over_strips(P, g, Z, w):
    """exact averages over all directions of  sum f(w_i),  #{i: w_i <= w},  and the minimum number of strips, maximum total width"""
    crit = sorted({(math.atan2(q[1]-p[1], q[0]-p[0])+PI/2) % PI for p, q in itertools.combinations(P, 2)})
    crit = [0.0]+crit+[PI]; If = It = 0.0; smin = 10**9; wmax = 0.0
    for a, b in zip(crit, crit[1:]):
        if b-a < 1e-13: continue
        B, pr = strips(P, g, Z, (a+b)/2); smin = min(smin, len(B)); tot = [0.0, 0.0]
        for bl in B:
            p, q = P[bl[0]], P[bl[-1]]; dx, dy = q[0]-p[0], q[1]-p[1]; R = math.hypot(dx, dy); ph = math.atan2(dy, dx)
            W = lambda x: R*math.cos(x-ph)                       # positive on (a,b)
            tot[0] += abs(W(a)); tot[1] += abs(W(b)); cut = [a, b]
            if R > w:
                c = math.acos(w/R)
                for k in (-2, -1, 0, 1, 2):
                    for s in (c, -c):
                        x = ph+s+k*PI
                        if a < x < b: cut.append(x)
            cut.sort()
            for x, y in zip(cut, cut[1:]):
                if W((x+y)/2) < w: It += y-x; If += (y-x)-(R/w)*(math.sin(y-ph)-math.sin(x-ph))
        wmax = max(wmax, *tot)                                   # the total width is concave on the interval only piecewise; endpoints and middle suffice as a check
        wmax = max(wmax, sum(pr[x[-1]]-pr[x[0]] for x in B))
    return If/PI, It/PI, smin, wmax

def chain(P, fam, g, h, Z, rho, w, tag, st):
    """all links; returns the numbers"""
    n = len(P); m = n//g; z = len(Z); Q = [i for i in range(n) if i not in Z]; D = diam(P, Q)
    ds = [(diam(P, S), S) for S in fam]; big = [d for d, S in ds if d > rho and not Z.intersection(S)]
    sh = [d for d in (dist(P[i], P[j]) for i, j in itertools.combinations(Q, 2)) if d <= rho]
    Ef, Et, smin, wmax = average_over_strips(P, g, Z, w); eps = 1e-9
    assert smin >= m-z and wmax <= D*(1+1e-12), (tag, "Lemma 7")
    a0 = h*(m-z-D/w); E = sum(1/d for d in sh)
    f = (a0, h*Ef, sum(F(w/d) for d in big)+h*sum(F(w/d) for d in sh), PI*w/8*(sum(1/d for d in big)+h*E))
    t = (a0, h*Et, sum(T(w/d) for d in big)+h*sum(T(w/d) for d in sh), w*(sum(1/d for d in big)+h*E))
    for name, c in (("F", f), ("T", t)):
        for i in range(3):
            assert c[i] <= c[i+1]+eps, (tag, name, "link", i, c)
            if c[i] > 0: st[(name, i)] = min(st.get((name, i), 9e9), c[i+1]/c[i])
    st["n"] = st.get("n", 0)+1
    return D, big, sh, E, f, t

def example():
    random.seed(20)
    P = [(round(x+random.uniform(-.33, .33), 2), round(y+random.uniform(-.33, .33), 2)) for x in range(5) for y in range(5)]
    P = [(round(100*x), round(100*y)) for x, y in P]             # integers: exact orientation tests; lengths below are divided by 100
    H, _ = holes(P, 6); fam = H[4]; n, g, m = 25, 5, 5; D = diam(P, range(n)); mn = min(dist(p, q) for p, q in itertools.combinations(P, 2))
    w = 2*D/m; print(f"n={n} g={g} m={m}  D={D/100:.3f}  smallest distance={mn/100:.3f}  spread={D/mn:.2f}  w=2D/m={w/100:.3f}")
    print("numbers of 3-,4-,5-,6-holes:", [len(H[k]) for k in (3, 4, 5, 6)])
    th = math.radians(20); B, pr = strips(P, g, set(), th); f = lambda x: max(0.0, 1-x/w); tot = 0; sf = 0; th_n = 0
    print("direction 20 degrees\n  strip  width  f(width)  thin?  4-holes inside   chosen hole: longest pair, its length, projection, f(projection)")
    for i, b in enumerate(B):
        W = pr[b[-1]]-pr[b[0]]; ins = [S for S in fam if set(S) <= set(b)]; tot += W; sf += f(W); th_n += W <= w
        S = max(ins, key=lambda S: diam(P, S)); a, c = longest(P, S); pa = abs(pr[a]-pr[c]); assert pa <= W+1e-9
        print(f"  {i+1}      {W/100:.3f}   {f(W):.3f}    {'yes' if W<=w else 'no '}      {len(ins)}          {tuple(x/100 for x in P[a])}-{tuple(x/100 for x in P[c])}  {dist(P[a],P[c])/100:.3f}  {pa/100:.3f}  {f(pa):.3f}")
    allf = sum(f(abs(pr[a]-pr[c])) for a, c in (longest(P, S) for S in fam))
    print(f"  total width {tot/100:.3f} <= D={D/100:.3f};  sum f(w_i)={sf:.3f} >= m-D/w={m-D/w:.3f};  thin strips {th_n} >= {m/2};  sum over all 4-holes of f(|e(L)|_u) = {allf:.3f}")
    st = {}; D, big, sh, E, cf, ct = chain(P, fam, g, 1, set(), 0.0, w, "ex", st)
    print("average over ALL directions")
    print("  (F) m-D/w <= avg sum f(w_i) <= sum_L avg f(|e(L)|_u) <= (pi w/8) sum 1/diam :", " <= ".join(f"{x:.3f}" for x in cf))
    print("  (T) m-D/w <= avg #thin      <= sum_L P(|e(L)|_u<=w)  <= w sum 1/diam        :", " <= ".join(f"{x:.3f}" for x in ct))
    S = sum(D/d for d in big); print(f"Theorem 4: sum_L D/diam(L) = {S:.1f} >= (2/pi) m^2 = {2/PI*m*m:.2f}   (short proof: m^2/4 = {m*m/4:.2f})")

def rand(seed, six=False):
    rng = random.Random(seed); st = {}; tests = 0
    for kind in ["disc", "grid", "clusters", "flat", "horton", "gridH"]:
        for n in ((60,) if six else (rng.randrange(20, 27), rng.randrange(30, 37))):
            P = sample(kind, n, rng); H, _ = holes(P, 6 if six else 5)
            for k, g, h in (((6, 30, 1),) if six else ((3, 3, 1), (4, 5, 1), (5, 10, 1), (3, 5, 7))):
                m = n//g; s = st.setdefault(f"{k}-holes ({g},{h})", {})
                for z in ({0, 1} if six else {0, 1, max(0, m-1)}):
                    if z >= m: continue
                    Z = set(rng.sample(range(n), z)); Q = [i for i in range(n) if i not in Z]; D = diam(P, Q)
                    for rho, w in ((0.0, 2*D/(m-z)), (D*10**rng.uniform(-2, 0), 2*D/(m-z)), (D*10**rng.uniform(-2, 0), D/(m-z)*rng.uniform(1.05, 6))):
                        chain(P, H[k], g, h, Z, rho, w, (kind, n, k, g, z), s); tests += 1
    print(f"seed {seed}{' six' if six else ''}: {tests} chains, 0 failures")
    for k, s in st.items(): print("   ", k, "smallest ratio of consecutive terms:", {f"{a[0]}{a[1]+1}": round(v, 4) for a, v in s.items() if a != "n"})

if __name__ == "__main__":
    a = sys.argv[1]
    if a == "example": example()
    else: rand(int(sys.argv[2]), a == "six")
