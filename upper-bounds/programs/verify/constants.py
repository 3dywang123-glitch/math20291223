# Symbolic and numerical check of the constants in Sections 1, 6, 8, 9 and 10.  Needs sympy and mpmath.   python constants.py
from sympy import symbols, Rational as R, pi, sqrt, sin, simplify, expand, N, Float
from mpmath import mp, mpf
import mpmath
p = 3/pi**2; be, ga = symbols('beta gamma')
# Section 6: the sums Sigma_{r,r'} (partial sums, 60 terms)
om = lambda s, t: R(3*max(s, t)-min(s, t), max(s, t)**2)
def Sigma(r, q, T=60):
    D = {1: {0: R(1)}, 2: {2**e: R(1, 2**e) for e in range(T)}, 3: {2**e: R(1, 2**e) for e in range(1, T)}}
    return sum(a*b*om(x, y) for x, a in D[r].items() for y, b in D[q].items() if x or y)
for (r, q), v in {(1, 2): 4, (1, 3): 1, (2, 2): R(208, 49), (2, 3): R(68, 49), (3, 3): R(26, 49)}.items(): assert abs(Sigma(r, q)-v) < R(1, 10**15), (r, q)
# Section 8: from the sums to the formulas (2) and (3)
al = pi**2/8-1; chi = pi**2*(2+sqrt(3))/36-1
c3 = p*(4+R(1, 24)+R(47, 108)+R(1, 81)+R(40, 9)*al-R(32, 9)*be+R(4, 9)*chi)
c6 = p*(R(26, 49)+R(1, 24)+R(5, 1323)-R(32, 2025)+R(2, 3)*al-R(32, 9)*be+R(16, 3)*ga+R(2, 9)*chi)
C3 = R(5, 3)+(2+sqrt(3))/27-p*(R(259, 648)+R(32, 9)*be); C6 = R(1, 4)+(2+sqrt(3))/54-p*(R(260869, 793800)+R(32, 9)*be-R(16, 3)*ga)
assert simplify(expand(c3-C3)) == 0 and simplify(expand(c6-C6)) == 0
assert abs(N(1/sin(pi/12)**2-4*(2+sqrt(3)), 30)) < 1e-25
# Section 10: the constant for perturbations with the same open pairs
floor = 1+R(295, 56)/pi**2; assert simplify(expand(floor-p*(4+R(1, 24)+2*(pi**2/6-1)-R(2, 7)))) == 0
# numerical values; the block 2^w < z < 2^(w+1) of a sum over odd z is a difference of trigamma functions
mp.dps = 30
block = lambda w: (mp.psi(1, mpf(2)**(w-1)+mpf(1)/2)-mp.psi(1, mpf(2)**w+mpf(1)/2))/4
b = mpmath.fsum(block(w)/mpf(2)**w for w in range(1, 90)); g = mpmath.fsum(block(w)/mpf(4)**w for w in range(1, 90))
assert 0 < b-sum(mpf(1)/(z*z*2**(z.bit_length()-1)) for z in range(3, 200001, 2)) < 1e-10
v3, v6 = [mpf(str(N(e.subs({be: Float(str(b), 30), ga: Float(str(g), 30)}), 25))) for e in (C3, C6)]
c = (v3, 2*v3+v6-1.5, v3+2*v6-1, v6)
print("beta = %s, gamma = %s" % (mp.nstr(b, 12), mp.nstr(g, 12))); print("c_3, ..., c_6 =", *[mp.nstr(x, 12) for x in c])
hz = sum(mpf(1)/z**2 for z in range(3, 400000) if z % 12 in (1, 11)); assert abs(hz-mpf(str(N(chi, 25)))) < 1e-6
bv = [mpf('1.619546'), mpf('1.939638'), mpf('1.020636'), mpf('0.200545')]; print("decrease in per cent (Table 1):", *[mp.nstr(100*(1-x/y), 3) for x, y in zip(c, bv)])
print("2p/30^3 = %s, 4.72 p = %s, 1 + 295/(56 pi^2) = %s" % (mp.nstr(6/mp.pi**2/27000, 6), mp.nstr(mpf('4.72')*3/mp.pi**2, 8), N(floor, 8)))
