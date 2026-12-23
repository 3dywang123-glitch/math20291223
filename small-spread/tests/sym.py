# Independent symbolic / high-precision check of every constant in spread.tex.
import sys
sys.stdout.reconfigure(encoding="utf-8")
from sympy import *
import mpmath as mp
mp.mp.dps = 30
ok = lambda name, c: print(("ok   " if bool(c) else "FAIL ") + name)

# ---------- Lemma 6 (angle) ----------
t, x, y, w, D, m, h, z, rho, n, g, Del, S, E = symbols('t x y w D m h z rho n g Delta S E', positive=True)
dens = 2/pi/sqrt(1-y**2)
ok("L6 density integrates to 1, mean 2/pi", simplify(integrate(dens,(y,0,1))-1)==0 and simplify(integrate(y*dens,(y,0,1))-2/pi)==0)
F1 = 1-2/(pi*t)
ok("L6 identity for t>=1", simplify(F1-(pi*t/8-(pi*t-4)**2/(8*pi*t)))==0)
I0 = integrate((1-x)/sqrt(1-x**2),(x,0,1))
ok("L6 bound for t<1: 2/pi*(pi/2-1) = 1-2/pi < pi/8", simplify(2/pi*I0-(1-2/pi))==0 and N(1-2/pi)<N(pi/8))
def F(tt):    # exact expectation by quadrature
    up = min(mp.mpf(1),tt)
    return mp.quad(lambda a: max(0,1-abs(mp.cos(a))/tt),[0,mp.acos(up),mp.pi/2])*2/mp.pi
worst = max((F(mp.mpf(k)/50)/(mp.pi*mp.mpf(k)/400),k/50) for k in range(1,400))
ok(f"L6 numerically: max ratio F(t)/(pi t/8) = {mp.nstr(worst[0],12)} at t={worst[1]} (4/pi={4/mp.pi})", worst[0]<=1+mp.mpf(10)**-20)
ok("L6 equality at t=4/pi", abs(F(4/mp.pi)-mp.mpf(1)/2)<1e-20)

# ---------- Theorem 4 ----------
lhs = h*(m-D/w)*8/(pi*w)                 # lower bound for sum 1/diam(L)
opt = solve(diff(lhs,w),w)
ok(f"T4 optimal w = {opt}", opt==[2*D/m])
ok("T4 constant 2h/pi m^2", simplify(D*lhs.subs(w,2*D/m)-2*h*m**2/pi)==0)

# ---------- Theorem 5 ----------
M = symbols('M',positive=True)           # M = m-z
cnt = solve(Eq(h*(M-D/w),pi*w/8*(S/rho+h*E)),S)[0].subs(w,2*D/M)
ok("T5 formula", simplify(cnt-h*rho*(2*M**2/(pi*D)-E))==0)

# ---------- Lemma 8 ----------
r = symbols('r',positive=True)
ok("L8 annulus integral 8 rho", simplify(4/pi*integrate(2*pi*r/r,(r,Rational(1,2),rho+Rational(1,2)))-8*rho)==0)
X,Y = symbols('X Y',real=True)
f = 1/sqrt(X**2+Y**2)
ok("L8 Laplacian of 1/|x| is |x|^-3 > 0", simplify(diff(f,X,2)+diff(f,Y,2)-(X**2+Y**2)**Rational(-3,2))==0)

# ---------- Theorem 9 ----------
val = h*rho*(2*m**2/(pi*Del)-4*n*rho)
ro = solve(diff(val,rho),rho)[0]
ok(f"T9 optimal rho = {ro}", simplify(ro-m**2/(4*pi*n*Del))==0)
ok("T9 bound h m^4/(4 pi^2 n Delta^2)", simplify(val.subs(rho,ro)-h*m**4/(4*pi**2*n*Del**2))==0)
ok("T9 remark: diameter threshold m^2 diam/(4 pi n Delta^2)", simplify(ro/Del-m**2/(4*pi*n*Del**2))==0)

# ---------- Proposition 11 ----------
Nn = symbols('N',positive=True)
A = 2/(pi*Del)*(Nn/(4*g))**2
ok("P11 A", simplify(A-Nn**2/(8*pi*g**2*Del))==0)
v = h*rho*(A-4*Nn*rho)
ok("P11 constant h/(1024 pi^2 g^4)", simplify(v.subs(rho,A/(8*Nn))-h/(1024*pi**2*g**4)*Nn**3/Del**2)==0)
bad=0                                    # m-z >= N/(4g) for all integers N>=4g, z<=N/(2g)
for G in range(2,34):
    for NN in range(4*G,4*G+6*G*G,1):
        zz=NN//(2*G)
        for z0 in {0,zz//2,zz}:
            if 4*G*((NN+z0)//G-z0) < NN: bad+=1
ok(f"P11 m-z >= N/(4g), brute force, failures={bad}", bad==0)

# ---------- Proposition 12 ----------
a,b,R = symbols('a b r',positive=True)
ok("P12 energy: (n^2/2) * b * int a/|x-y| = pi a b rho n^2", simplify(n**2/2*b*integrate(2*pi*r*a/r,(r,0,rho))-pi*a*b*rho*n**2)==0)
ok("P12 main term: 2(bn/(2g))^2/(pi*2r) = b^2n^2/(4 pi r g^2)", simplify(2*(b*n/(2*g))**2/(pi*2*R)-b**2*n**2/(4*pi*R*g**2))==0)

# ---------- Proposition 13 ----------
Xx = symbols('Xx',positive=True)
rr = 2*pi*Xx*D/m**2; ww=4*D/m
ok("P13 pi w X/(8 rho) = m/4 and D/w = m/4", simplify(pi*ww*Xx/(8*rr)-m/4)==0 and simplify(D/ww-m/4)==0)

# ---------- exponents and sizes ----------
gam = symbols('gam')
ok("exponents: 3-2g=20/11 -> 13/22, 3-2g=4/3 -> 5/6", solve(3-2*gam-Rational(20,11),gam)==[Rational(13,22)] and solve(3-2*gam-Rational(4,3),gam)==[Rational(5,6)])
al = sqrt(2*sqrt(3)/pi); print("     alpha_0 =", N(al,8))
c6 = N(1/(4*pi**2*30**4*al**2),6); c5=N(1/(4*pi**2*10**4*al**2),6)
print("     dense constants (asymptotic): X6 >=",c6,"n^2, X5 >=",c5,"n^2;  X6 bound beats n/30 for n >", N(1/(30*c6),6))
