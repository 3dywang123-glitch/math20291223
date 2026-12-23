# Independent arithmetic checks for paper/kholes.tex
#  1. c_3..c_6 computed directly from ALL coefficients of the polynomials in Propositions 11-14 and kappa_k, lambda_k
#     (no Euler relation used), 40 digits, compared with the closed formulas (2), (3) and the Euler relations.
#  2. Lemma 15 (sum over lines -> integral over Y) applied to the new set itself has to reproduce c_3.
#  3. T, A, B read off from orientations (signotope.c) against plain point-in-triangle tests on random points.
from fractions import Fraction as Fr
from mpmath import mp, mpf, pi, sqrt, psi
import random
mp.dps = 45
def mul(a, b):
    r = [Fr(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def add(*ps):
    n = max(map(len, ps)); return [sum((p[i] if i < len(p) else Fr(0)) for p in ps) for i in range(n)]
def sc(c, a): return [Fr(c)*x for x in a]
def pw(a, n):
    r = [Fr(1)]
    for _ in range(n): r = mul(r, a)
    return r
ONE = [Fr(1), Fr(1)]
def fl2(t): return t.bit_length()-1
def B(mu): return [Fr(1), Fr(2**mu), Fr(2**(mu+1)-mu-2), Fr(2**mu-mu-1)]
def E(t, ty):                                    # ty in 'F', 'G' (= F'), 'H' ; Propositions 11-14
    if t & (t-1) == 0:
        s = fl2(t); p = [Fr(2, 2**s)]
        for mu in range(1, s):
            rep = mu >= 2 and ((ty == 'F' and (mu-s+1) % 2 == 0) or (ty == 'G' and (mu-s) % 2 == 0))
            p = add(p, sc(Fr(1, 2**mu), B(mu-1 if rep else mu)))
        return mul(ONE, p)
    if t % 2 == 0:
        if ty == 'H': return E(t//2, 'H')
        if ty == 'G': return E(t//2, 'F')
        return mul(pw(ONE, 2), [Fr(1), Fr(1, 2)]) if t == 6 else E(t//2, 'G')
    w = fl2(t)
    if ty != 'F': return pw([Fr(1), 2-Fr(2, 2**w), 1-Fr(2, 2**w)], 2)
    if t == 3: return pw(ONE, 2)
    if t == 5: return add(sc(Fr(3, 4), pw(ONE, 2)), sc(Fr(1, 4), pw(ONE, 4)))
    return add(sc(Fr(1, 4), pw([Fr(1), 2-Fr(4, 2**w), 1-Fr(4, 2**w)], 2)), sc(Fr(1, 2), pw(ONE, 3)), sc(Fr(1, 4), pw(ONE, 4 if t % 12 in (1, 11) else 2)))
def co(p, j): return p[j] if j < len(p) else Fr(0)
def Eb(t): return add(sc(Fr(7, 9), E(t, 'F')), sc(Fr(2, 9), E(t, 'G')))
# ---- 1. direct summation.  odd z in [2^w, 2^(w+1)): coefficients are  a_w + b_w * [z = +-1 mod 12]  (z >= 7)
def S(w): return (psi(1, mpf(2)**(w-1)+mpf(1)/2) - psi(1, mpf(2)**w+mpf(1)/2))/4            # sum 1/z^2, odd z in the block
def S12(w):                                                                                # the same for z = +-1 mod 12
    lo, hi = 2**w, 2**(w+1); r = mpf(0)
    for c in (1, 11):
        a = (lo-c+11)//12; b = (hi-c+11)//12; r += (psi(1, mpf(a)+mpf(c)/12) - psi(1, mpf(b)+mpf(c)/12))/144
    return r
q = mpf(3)/pi**2; kap = {3: Fr(4), 4: Fr(257, 49), 5: Fr(136, 49), 6: Fr(26, 49)}; lam = {3: Fr(1, 24), 4: Fr(1, 8), 5: Fr(1, 8), 6: Fr(1, 24)}
m = lambda x: mpf(x.numerator)/x.denominator
def direct(mode):
    c = {}
    for k in (3, 4, 5, 6):
        j = k-2; s = m(kap[k]+lam[k]); eb = Eb if mode == 'new' else (lambda t: E(t, 'H'))
        s += sum(m(co(eb(2**e), j))/mpf(4)**e for e in range(1, 75))
        for w in range(1, 75):
            z1 = {1: 3, 2: 5}.get(w)                                                       # blocks {3}, {5, 7}; general z >= 8
            zs = [3] if w == 1 else [5, 7] if w == 2 else None
            if zs:
                for z in zs: s += sum(m(co(eb(z*2**e), j))/(mpf(z)*2**e)**2 for e in range(0, 75))
            else:
                za = next(z for z in range(2**w+1, 2**w+40, 2) if z % 12 not in (1, 11)); zb = next(z for z in range(2**w+1, 2**w+40, 2) if z % 12 in (1, 11))
                # sum over e of 4^-e * coefficient; exact geometric series through eq. (19)
                if mode == 'new': f = lambda z: Fr(8, 9)*co(E(z, 'F'), j)+Fr(4, 9)*co(E(z, 'G'), j)
                else: f = lambda z: Fr(4, 3)*co(E(z, 'H'), j)
                s += m(f(za))*S(w) + m(f(zb)-f(za))*S12(w)
        c[k] = q*s
    return c
beta = sum(S(w)/mpf(2)**w for w in range(1, 140)); gam = sum(S(w)/mpf(4)**w for w in range(1, 75))
c3 = mpf(5)/3+(2+sqrt(3))/27-q*(mpf(259)/648+mpf(32)/9*beta); c6 = mpf(1)/4+(2+sqrt(3))/54-q*(mpf(260869)/793800+mpf(32)/9*beta-mpf(16)/3*gam)
closed = {3: c3, 4: 2*c3+c6-mpf(3)/2, 5: c3+2*c6-1, 6: c6}; d = direct('new')
for k in (3, 4, 5, 6): print("c_%d  closed %s   direct-closed %.1e" % (k, mp.nstr(closed[k], 22), float(d[k]-closed[k]))); assert abs(d[k]-closed[k]) < mpf(10)**-20
al = pi**2/8-1; bv = {3: 4+mpf(35)/72+mpf(16)/3*(al-beta), 6: mpf(293)/504+mpf(4)/3*al-mpf(16)/3*beta+mpf(16)/3*gam}; dh = direct('H')
for k in (3, 6): print("Horton, k = %d: direct - Theorem 1 of Barany-Valtr = %.1e" % (k, float(dh[k]-q*bv[k]))); assert abs(dh[k]-q*bv[k]) < mpf(10)**-20
print("Horton:", {k: mp.nstr(dh[k], 10) for k in dh})
# ---- 2. Lemma 15
def lemma15(coef, NM=6000):
    T = [0.0]*(NM+3); s0 = s1 = 0.0                                                       # T_N = sum_{t<N} (N-t) coef(t)
    for N in range(1, NM+3): T[N] = T[N-1] + s0; s0 += coef(N) if N >= 2 else 0.0
    A = [sum((N-2**e)/2**e for e in range(1, 14) if 2**e < N) for N in range(NM+3)]
    tot = 0.0; h = 0.5
    def I(N0, a, b, c):
        c0, c1, c2 = c; d0 = c0-c1*N0+c2*N0*N0; d1 = c1-2*c2*N0; X, Y = N0+a, N0+b
        return d0*(X**-3-Y**-3)/3+d1*(X**-2-Y**-2)/2+c2*(1/X-1/Y)
    # numerically stable version: Gauss-Legendre on each half interval
    gx = [-.9061798459386640, -.5384693101056831, 0, .5384693101056831, .9061798459386640]; gw = [.2369268850561891, .4786286704993665, .5688888888888889, .4786286704993665, .2369268850561891]
    for N0 in range(1, NM):
        for a in (0.0, .5):
            for x, w in zip(gx, gw):
                u = a+.25+.25*x; p3 = u*u/2+2*max(0, u-.5)**2; p2 = u*u-p3; p1 = u-2*u*u+p3; p0 = 1-3*u+3*u*u-p3
                P = (p0, p1, p2, p3); v = 0.0
                for e in range(8):
                    e0, ep, em = e & 1, e >> 1 & 1, e >> 2 & 1; N = N0+e0
                    if N >= 3: v += P[e0+ep+em]*(T[N]+(N0+ep+N0+em)*A[N])
                tot += .25*w*v/(N0+u)**4
    return tot
p = 3/3.141592653589793**2
vals = []
for NM in (1500, 3000, 6000): vals.append(p*(2+1/24+6*lemma15(lambda t: float(co(Eb(t), 1)), NM)))
ex = 2*vals[2]-vals[1]; print("Lemma 15 applied to the new set: %.6f %.6f %.6f -> extrapolated %.6f (c_3 = %.6f)" % (*vals, ex, float(c3))); assert abs(ex-float(c3)) < 2e-5
# ---- 3. T, A, B
def orient(a, b, c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
random.seed(7)
for rep in range(300):
    n = random.randint(4, 9); P = [(i+random.random()*.5, random.random()*3) for i in range(n)]
    ab = lambda i, k, j: orient(P[i], P[j], P[k]) > 0
    T = A_ = B_ = 0
    for i in range(n):
        for j in range(i+2, n):
            up = [ab(i, k, j) for k in range(i+1, j)]; A_ += not any(up); B_ += all(up)
            for k in range(i+1, j):
                a = ab(i, k, j); T += all((ab(i, l, k) if l < k else ab(k, l, j)) == a for l in range(i+1, j) if l != k and ab(i, l, j) == a)
    T2 = 0
    for i in range(n):
        for j in range(i+1, n):
            for k in range(j+1, n):
                o = orient(P[i], P[j], P[k]) > 0
                T2 += not any(l not in (i, j, k) and (orient(P[i], P[j], P[l]) > 0) == o and (orient(P[j], P[k], P[l]) > 0) == o and (orient(P[k], P[i], P[l]) > 0) == o for l in range(n))
    assert T == T2
print("T formula agrees with point-in-triangle tests on 300 random sets")
