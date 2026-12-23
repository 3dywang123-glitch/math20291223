# Second evaluation of the integral in the proof of Theorem 2, written from the text of the paper.  Needs numpy.
# Input: the tables of words.cpp (N <= 9) and windows.cpp (bound (c)).  Gauss-Legendre quadrature in double precision.
#   python integral.py          windows of 8 and 9 points
#   python integral.py no9      windows of 8 points only; this is not enough for 1.43
import math, os, sys
from fractions import Fraction as Fr
from functools import lru_cache
import numpy as np
here = os.path.dirname(os.path.abspath(__file__))
par = {}
for n in range(3, 10):
    S = {tuple(map(int, ln.split())) for ln in open(os.path.join(here, 'tables', f'words_N{n}.txt')) if ln[0] != 'N'}
    par[n] = [p for p in S if not any(q != p and all(q[i] <= p[i] for i in range(3)) for q in S)]
D = {}
for W in (8, 9):
    for ln in open(os.path.join(here, 'tables', f'windows_{W}.txt')):
        a = list(map(int, ln.split())); D[W, a[0], a[1], a[2]] = a[3:]
USE9 = not (len(sys.argv) > 1 and sys.argv[1] == 'no9')
def h3(N):                                        # lower bound for h_3(N)
    if N <= 9: return Fr(min(p[0] for p in par[N]))
    v = Fr(N*N-5*N+7)
    return max(v, Fr(math.ceil(Fr(7*N*N-32*N+22, 7)))) if N >= 12 else v
@lru_cache(None)
def Phi(N, x, y):                                 # lower bound for Phi_N(x,y)
    if N <= 2: return Fr(0)
    if N <= 9: return Fr(min(t+x*a+y*b for t, a, b in par[N]))
    z = min(x, y); b = h3(N)+(N-2)*z                                                               # (b)
    if N <= 40:
        c = [Phi(N-1, x, y)+N-2+z, b]                                                              # (a)
        for W in ((8, 9) if USE9 else (8,)):                                                       # (c)
            for v in {(x, y), (y, x)}:
                for j, d in enumerate(D.get((W, N, *v), ())): c.append(Fr(d, 4)+Fr(j, 8)*(N-W)*(N-W+1)+(1-Fr(j, 4))*h3(N))
        return max(c)
    if N <= 200: return max(b, Phi(40, 39, 39)+38*(z-39)+sum(n-2+z for n in range(41, N+1)))       # (a), repeatedly
    return b
xs, ws = np.polynomial.legendre.leggauss(24)
U = np.concatenate([(xs+1)/4, (xs+1)/4+.5]); V = np.concatenate([ws/4, ws/4])                      # nodes in [0,1/2] and [1/2,1]
q = U*U/2+2*np.maximum(0, U-.5)**2; P = [1-3*U+3*U*U-q, U-2*U*U+q, U*U-q, q]                       # joint distribution of the three numbers
def piece(N0, g, only=None):
    f = np.zeros_like(U)
    for a in (0, 1):
        if only is not None and N0+a != only: continue
        for b in (0, 1):
            for c in (0, 1): f = f+P[a+b+c]*float(g(N0+a, N0+b, N0+c))
    return float(np.sum(V*f/(N0+U)**4))
def total(g, top, only=None): return math.fsum(piece(N0, g, only) for N0 in range(2, top))
p = 3/math.pi**2
if __name__ == '__main__':
    v = 2+6*total(Phi, 2000)
    print(f"windows of {'8 and 9' if USE9 else '8'} points: 2 + 6 (integral over Y <= 2000) = {v:.6f}, times p = {v*p:.6f}; needed for 1.43: {1.43/p:.6f}")
