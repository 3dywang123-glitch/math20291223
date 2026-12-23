# Table 2 and the statements below it, from the formulas in Sections 3 and 7 and the tables used by integral.py.
#   python table2.py
import math
from fractions import Fraction as Fr
import integral as I
def coeff(t, ty):                                 # [q] E_t for the types "F", "G" (= F') and "H", Propositions 11-14
    if t & (t-1) == 0:
        s = t.bit_length()-1; return Fr(s)-sum(Fr(1, 2) for mu in range(2, s) if (ty == 'F' and (s-mu) % 2 == 1) or (ty == 'G' and (s-mu) % 2 == 0))
    e = 0; z = t
    while z % 2 == 0: z //= 2; e += 1
    w = z.bit_length()-1; H = 4-Fr(4, 2**w)
    if ty == 'H': return H
    tt = ty if e % 2 == 0 else {'F': 'G', 'G': 'F'}[ty]
    r = 3-Fr(2, 2**w)+(Fr(1, 2) if z % 12 in (1, 11) else 0) if tt == 'F' else H
    if z == 3 and ((ty == 'F' and e % 2 == 1) or (ty == 'G' and e >= 2 and e % 2 == 0)): r += Fr(1, 2)
    return r
def T(N, new): return sum((N-t)*((Fr(7, 9)*coeff(t, 'F')+Fr(2, 9)*coeff(t, 'G')) if new else coeff(t, 'H')) for t in range(2, N))
def AB(N): return sum((N-2**e)*Fr(1, 2**e) for e in range(1, 20) if 2**e < N)                      # average of A and of B
_c = {}
def g(N, x, y):                                   # average contribution of a line of P_m
    if N <= 2: return Fr(0)
    if N not in _c: _c[N] = (T(N, True), AB(N))
    return _c[N][0]+(x+y)*_c[N][1]
row = (3, 4, 5, 6, 7, 8, 9, 10, 12, 16)
print('N                 ', *('%6d' % N for N in row))
print('lower bound       ', *('%6.0f' % float(I.Phi(N, N, N)) for N in row))
print('average for P_m   ', *('%6.1f' % float(g(N, N, N)) for N in row))
print('average for [BV]  ', *('%6.1f' % float(T(N, False)+2*N*AB(N)) for N in row))
print('ratio P_m / bound for N = 3, ..., 9:', *('%.4f' % float(g(N, N, N)/I.Phi(N, N, N)) for N in range(3, 10)))
c3 = 1.60144649906; gap = c3/I.p-(2+6*I.total(I.Phi, 2000)); short = 6*sum(I.total(g, 62, only=n)-I.total(I.Phi, 62, only=n) for n in range(2, 10))
print('share of the lines with at least 10 points in the difference between c_3 and the lower bound: %.3f' % (1-short/gap))
