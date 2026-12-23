# Independent, sample-by-sample check of every structural statement used in the proof
# (big-integer heights; shares no code with kh.c).
#
#   python verify_lemmas.py [TMAX_ODD] [TMAX_EVEN] [SAMPLES] [SEED]
#
# Heights.  sigma_l(i) = s_l(i mod 2^l) * (-1)^(bit l of i),  s_l random signs.
#   Horton            : tiers sigma_0, sigma_1, sigma_2, ...
#   merged, phase 0   : tiers 2 sigma_0 + sigma_1, 2 sigma_2 + sigma_3, ...
#   merged, phase 1   : tiers sigma_0, 2 sigma_1 + sigma_2, 2 sigma_3 + sigma_4, ...
# Tiers are combined into one integer with a huge base, i.e. compared lexicographically.
import random, sys

TODD  = int(sys.argv[1]) if len(sys.argv) > 1 else 121
TEVEN = int(sys.argv[2]) if len(sys.argv) > 2 else 160
SAMP  = int(sys.argv[3]) if len(sys.argv) > 3 else 6
rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
BASE = 1 << 24
LEV = 14

class Flips:
    def __init__(self): self.d = {}
    def get(self, l, c):
        k = (l, c)
        if k not in self.d: self.d[k] = rng.choice((1, -1))
        return self.d[k]
    def sigma(self, l, i): return self.get(l, i & ((1 << l) - 1)) * (-1 if (i >> l) & 1 else 1)

def tiers(kind):
    if kind == 'H': return [((l, 1),) for l in range(LEV)]
    if kind == 'M0': return [((l, 2), (l + 1, 1)) for l in range(0, LEV, 2)]
    if kind == 'M1': return [((0, 1),)] + [((l, 2), (l + 1, 1)) for l in range(1, LEV - 1, 2)]
TI = {k: tiers(k) for k in ('H', 'M0', 'M1')}

def height(kind, fl, i):
    h = 0
    for tr in TI[kind]: h = h * BASE + sum(w * fl.sigma(l, i) for l, w in tr)
    return h
def top(kind, fl, i): return sum(w * fl.sigma(l, i) for l, w in TI[kind][0])

def orient(pos, h, a, b, c):               # a < b < c indices; +1 = left turn (b below chord ac)
    return ((pos[b] - pos[a]) * (h[c] - h[a]) - (pos[c] - pos[a]) * (h[b] - h[a]))

def open_edges(pos, h, side):              # side=-1: all points between lie ABOVE the edge ("open down")
    n = len(pos); E = []
    for a in range(n):
        best = None                        # extreme slope so far as a fraction
        for b in range(a + 1, n):
            num, den = side * -1 * (h[b] - h[a]), pos[b] - pos[a]
            if best is None or num * best[1] < best[0] * den: E.append((a, b)); best = (num, den)
    return E

def chain_gf(pos, h, side, first=None, last=None):
    """generating function sum q^(#vertices) over chains all of whose edges are open on `side`
       (side=-1: edges open down, chain is a cap; side=+1: edges open up, chain is a cup)."""
    n = len(pos); E = open_edges(pos, h, side); inn = [[] for _ in range(n)]
    cnt = {}
    for a, b in sorted(E, key=lambda e: e[1]):
        pass
    byend = [[] for _ in range(n)]
    out = [[] for _ in range(n)]
    for a, b in E: out[a].append(b)
    poly = {}
    def add(p, q):
        for k, v in q.items(): p[k] = p.get(k, 0) + v
    for a in range(n):                      # process by start vertex of the edge
        for b in out[a]:
            g = {}
            if first is None or a == first: g[2] = 1
            for (z, gz) in byend[a]:
                o = orient(pos, h, z, a, b)
                if (o < 0) == (side < 0): add(g, {k + 1: v for k, v in gz.items()})
            if g:
                byend[b].append((a, g))
                if last is None or b == last: add(poly, g)
    for i in range(n):
        if (first is None or i == first) and (last is None or i == last): add(poly, {1: 1})
    return poly

def UL(kind, fl, t):
    """upper / lower chain polynomials (in q^{interior vertices}) of 1-line polygons with base (0,t)"""
    H = [height(kind, fl, i) for i in range(t + 1)]
    up = [0] + [i for i in range(1, t) if t * (H[i] - H[0]) > i * (H[t] - H[0])] + [t]
    lo = [0] + [i for i in range(1, t) if t * (H[i] - H[0]) < i * (H[t] - H[0])] + [t]
    assert len(up) + len(lo) == t + 3
    res = []
    for S, side in ((up, -1), (lo, +1)):
        P = chain_gf(S, [H[i] for i in S], side, 0, len(S) - 1)
        res.append({k - 2: v for k, v in P.items()})
    return res[0], res[1]
def norm(p): return {k: v for k, v in p.items() if v}
def pmul(a, b):
    r = {}
    for i, x in a.items():
        for j, y in b.items(): r[i + j] = r.get(i + j, 0) + x * y
    return norm(r)
def sub_gf(kind, fl, S, side, first=None, last=None):
    """chains inside the subsequence S (positions), as polynomial in q^{#vertices}"""
    return norm(chain_gf(S, [height(kind, fl, i) for i in S], side, first, last))
one = {0: 1}; Q1 = {0: 1, 1: 1}
def shift(p, d): return {k + d: v for k, v in p.items()}

bad = {}
def check(name, ok, info):
    s = bad.setdefault(name, [0, 0, []]); s[0] += 1
    if not ok:
        s[1] += 1
        if len(s[2]) < 12: s[2].append(info)

# ---------- Lemma A: open edges and turns agree with Horton
for kind in ('M0', 'M1'):
    for rep in range(40):
        fl = Flips(); n = 129; pos = list(range(n))
        hH = [height('H', fl, i) for i in pos]; hM = [height(kind, fl, i) for i in pos]
        for side in (-1, +1):
            EH, EM = open_edges(pos, hH, side), open_edges(pos, hM, side)
            check(f'A(i) open edges {kind}', EH == EM, rep)
            out = [[] for _ in pos]
            for a, b in EH: out[a].append(b)
            ok = all((orient(pos, hH, a, b, c) > 0) == (orient(pos, hM, a, b, c) > 0) for a, b in EH for c in out[b])
            check(f'A(ii) turns {kind}', ok, rep)
            check(f'A chain gf {kind}', norm(chain_gf(pos, hH, side)) == norm(chain_gf(pos, hM, side)), rep)

# ---------- phase 1, odd t: 1-line polygons coincide with Horton
for t in range(3, TODD + 1, 2):
    for rep in range(SAMP):
        fl = Flips(); check('R1 phase 1, odd t: (U,L) = Horton', [norm(x) for x in UL('M1', fl, t)] == [norm(x) for x in UL('H', fl, t)], t)

# ---------- phase 0, odd t: the four cases
def setcase(t, l, h):
    while True:
        fl = Flips()
        if top('M0', fl, 0) == l and top('M0', fl, t) == h: return fl
for t in range(3, TODD + 1, 2):
    Z = t % 8 in (5, 7); pm = t % 12 in (1, 11)
    for rep in range(SAMP):
        fl = setcase(t, -1, 1); U, L = map(norm, UL('M0', fl, t))
        S1 = [i for i in range(t % 4, t + 1, 4)]; S0 = [i for i in range(0, t + 1, 4)]
        Uc = shift(sub_gf('M0', fl, S1, -1, None, len(S1) - 1), -1); Lc = shift(sub_gf('M0', fl, S0, +1, 0, None), -1)
        check('R2 case (-1,+1): chains of the two end classes', (U, L) == (norm(Uc), norm(Lc)), t)
        fl = setcase(t, -3, 3); U, L = map(norm, UL('M0', fl, t))
        want = pmul(Q1, Q1) if pm else Q1
        check('R2 case (-3,+3): (1+q)^(1+[t=+-1 mod 12])', U == want and L == want, t)
        fl = setcase(t, -1, 3); U, L = map(norm, UL('M0', fl, t))
        check('R2 case (-1,+3): U=(1+q)(1+Zq), L=(1+q)(1+(1-Z)q)', U == (pmul(Q1, Q1) if Z else Q1) and L == (Q1 if Z else pmul(Q1, Q1)), t)
        fl = setcase(t, -3, 1); U, L = map(norm, UL('M0', fl, t))
        check('R2 case (-3,+1): U L = (1+q)^3', pmul(U, L) == pmul(Q1, pmul(Q1, Q1)), t)

# ---------- even t, not a power of two: reduction to t/2 in the other phase
for t in range(6, TEVEN + 1, 2):
    if t & (t - 1) == 0: continue
    for rep in range(SAMP):
        fl = Flips()
        even = list(range(0, t + 1, 2))
        for kind in ('M0', 'M1'):
            U, L = map(norm, UL(kind, fl, t))
            H = [height(kind, fl, i) for i in even]; m = len(even) - 1
            up = [0] + [i for i in range(1, m) if m * (H[i] - H[0]) > i * (H[m] - H[0])] + [m]
            lo = [0] + [i for i in range(1, m) if m * (H[i] - H[0]) < i * (H[m] - H[0])] + [m]
            Ue = norm(shift(chain_gf(up, [H[i] for i in up], -1, 0, len(up) - 1), -2))
            Le = norm(shift(chain_gf(lo, [H[i] for i in lo], +1, 0, len(lo) - 1), -2))
            check(f'R3 {kind} even t: only even positions matter', (U, L) == (Ue, Le), t)

# ---------- powers of two
for s in range(1, 9):
    t = 1 << s
    for rep in range(SAMP * 4):
        fl = Flips()
        for kind in ('H', 'M0', 'M1'):
            U, L = map(norm, UL(kind, fl, t))
            eps = [fl.sigma(j, 0) for j in range(s)]          # sign of the end points at level j
            # nearest class on each side: largest j with eps_j = -1 (class above), = +1 (class below)
            want = []
            for sg, side in ((-1, -1), (+1, +1)):
                js = [j for j in range(s) if eps[j] == sg]
                if not js: want.append(one); continue
                j = max(js); C = list(range(1 << j, t, 2 << j))
                first = (kind == 'M0' and j % 2 == 0) or (kind == 'M1' and j % 2 == 1)   # first level of a merged pair
                if first and s - j >= 3:                       # only the nearer half of the class survives
                    tier_h = {i: 2 * fl.sigma(j, i) + fl.sigma(j + 1, i) for i in C}
                    near = min(tier_h.values(), key=abs); C = [i for i in C if tier_h[i] == near]
                W = sub_gf(kind, fl, C, side)
                w = dict(W); w[0] = 1; want.append(norm(w))
            check(f'R4 {kind} t=2^s: U,L = 1 + chains of the nearest class', [U, L] == want, t)

for k, (n, b, ex) in bad.items(): print(f"{'OK ' if b == 0 else 'BAD'} {k}: {n} checks, {b} failures", ("at t = " + str(sorted(set(ex)))) if b else "")
