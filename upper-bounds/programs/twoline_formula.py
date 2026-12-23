# Two-line polygons counted by pairs of adjacent lattice lines.
# A 2-line k-gon = open cap with r vertices on a line + open cup with k-r vertices on the adjacent line below.
# Summing over directions, a pair of chains with spans s, s' (in lattice steps) has weight (in units of p n^2)
#     W(s,s') = 6 int_m^oo (M-s)(M-s') M^-4 dM = (3m - l)/m^2,   m = max(s,s'), l = min(s,s').
# Horton-type sequences have per point:  c_1(0)=1,  c_2(2^i)=2^-i (i>=0),  c_3(2^i)=2^-i (i>=1).
# Area-1/2 triangles are seen from 3 line pairs and unit parallelograms from 2, hence the corrections.
from fractions import Fraction as F
import sympy as sp

i, j = sp.symbols('i j', integer=True, positive=True)
def W(s, t):
    m, l = max(s, t), min(s, t)
    return F(3*m - l, m*m) if m else None
def total(k, S=40):
    c = {1: {0: F(1)}, 2: {2**a: F(1, 2**a) for a in range(S)}, 3: {2**a: F(1, 2**a) for a in range(1, S)}}
    tot = F(0)
    for r in (1, 2, 3):
        q = k - r
        if q not in c: continue
        for s, x in c[r].items():
            for t, y in c[q].items():
                if s == t == 0: continue
                tot += x*y*W(s, t)
    if k == 3: tot -= F(2, 3)*c[2][1]*2*W(1, 0)       # s = 1 counted 3 times
    if k == 4: tot -= F(1, 2)*W(1, 1)                 # unit parallelograms counted twice
    return tot
BV = {3: F(10, 3)+F(2, 3), 4: F(29, 7)+F(54, 49), 5: F(16, 7)+F(24, 49), 6: F(10, 21)+F(8, 147)}
for k in (3, 4, 5, 6):
    t = total(k)
    print(f"k={k}: line-pair formula {float(t):.12f}   Barany-Valtr 2-line total {BV[k]} = {float(BV[k]):.12f}   diff {float(t-BV[k]):+.1e}")
