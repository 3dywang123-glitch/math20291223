# Compares the output of oneline.cpp with the closed forms in Propositions 11-14, typed in from the text of the paper.
#   python oneline_compare.py FILE ...
import sys
from fractions import Fraction as Q
def mul(a, b):
    r = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def lin(*terms):
    n = max(len(p) for _, p in terms); return [sum(c*(p[i] if i < len(p) else 0) for c, p in terms) for i in range(n)]
def power(n):                                     # (1+q)^n
    r = [Q(1)]
    for _ in range(n): r = mul(r, [Q(1), Q(1)])
    return r
def E(ty, t):                                     # ty = "F", "F'" or "H"
    w = t.bit_length()-1
    if t == 2**w:                                 # Proposition 14
        s = w; B = lambda mu: [Q(1), Q(2**mu), Q(2**(mu+1)-mu-2), Q(2**mu-mu-1)]
        tr = [(Q(2, 2**s), [Q(1)])]
        for mu in range(1, s):
            repl = 2 <= mu <= s-1 and ((ty == "F" and (mu-(s-1)) % 2 == 0) or (ty == "F'" and (mu-s) % 2 == 0))
            tr.append((Q(1, 2**mu), B(mu-1) if repl else B(mu)))
        return mul([Q(1), Q(1)], lin(*tr))
    if t % 2 == 0:                                # Proposition 13
        if ty == "H": return E("H", t//2)
        if ty == "F'": return E("F", t//2)
        return mul(power(2), [Q(1), Q(1, 2)]) if t == 6 else E("F'", t//2)
    if ty in ("H", "F'"): u = [Q(1), 2-Q(2, 2**w), 1-Q(2, 2**w)]; return mul(u, u)          # Proposition 11
    if t == 3: return power(2)                    # Proposition 12
    if t == 5: return lin((Q(3, 4), power(2)), (Q(1, 4), power(4)))
    u = [Q(1), 2-Q(4, 2**w), 1-Q(4, 2**w)]
    return lin((Q(1, 4), mul(u, u)), (Q(1, 2), power(3)), (Q(1, 4), power(4 if t % 12 in (1, 11) else 2)))
total = bad = 0
for f in sys.argv[1:]:
    n = 0; ts = set()
    for ln in open(f):
        a = ln.split(); ty = {"0": "F", "1": "F'", "2": "H"}[a[0]]; t = int(a[2])
        e = [float(x) for x in E(ty, t)]; e += [0.0]*(7-len(e)); n += 1; ts.add(t)
        if max(abs(float(x)-y) for x, y in zip(a[3:], e)) > 1e-12: bad += 1; print("MISMATCH", f, a, e)
    total += n; print(f, n, "polynomials, t =", min(ts), "...", max(ts))
print(total, "compared,", bad, "mismatches")
sys.exit(bad > 0)
