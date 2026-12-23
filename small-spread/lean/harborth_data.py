# Generates Spread/HarborthData.lean, the resolution proof used in Spread/Harborth.lean.
#   python harborth_data.py path/to/cadical        (cadical is part of the Lean toolchain)
# The Lean kernel checks the proof; nothing in this script or in the solver has to be trusted.
import itertools as I, os, subprocess, sys, tempfile
N = 10
def r3(a, b, c): return a+b*(b-1)//2+c*(c-1)*(c-2)//6                      # number of the triple a < b < c
def so(x, y, z):                                                           # literal: x, y, z is oriented counterclockwise
    return (r3(*sorted((x, y, z))), ((x > y)+(x > z)+(y > z)) % 2 == 0)
def hh(x, y, z): return 120+r3(*sorted((x, y, z)))                         # variable: the triangle x y z is empty
def ins(p, a, b, c):                                                       # variable: p lies in the triangle a b c
    return 240+2*(10*r3(a, p, b)+c) if p < b else 240+2*(10*r3(a, b, p)+c)+1
def lits(code):                                                            # the clause with this number, as in Harborth.lean
    ty = code//10**6; d = [code//10**k % 10 for k in (5, 4, 3, 2, 1, 0)]
    if ty == 1:
        s, i, a, b, c, e = d; t = [r3(a, b, c), r3(a, b, e), r3(a, c, e), r3(b, c, e)]; del t[i]
        return [(t[0], s == 0), (t[1], s != 0), (t[2], s == 0)]
    if ty == 2:
        a, b, c = d[3:]; return [(120+r3(a, b, c), True)]+[(ins(p, a, b, c), True) for p in range(N) if a < p < c and p != b]
    if ty == 3:
        k, a, b, c, p = d[1:]; w = (ins(p, a, b, c), False); e = r3(a, b, c); f = r3(a, p, c); g = r3(a, p, b) if p < b else r3(b, p, c)
        return [w]+[[(e, False), (f, True)], [(e, True), (f, False)], [(e, False), (g, False)], [(e, True), (g, True)]][k]
    if ty == 4:
        v = d[1:]; return [(a, not s) for a, s in (so(*t) for t in I.combinations(v, 3))]+[(hh(v[0], v[i], v[i+1]), False) for i in (1, 2, 3)]
    if ty == 5: return [(r3(0, d[4], d[5]), True)]
def codes():
    for i, j in I.combinations(range(1, N), 2): yield 5*10**6+10*i+j
    for a, b, c, e in I.combinations(range(1, N), 4):
        for i in range(4):
            for s in (0, 1): yield 10**6+s*10**5+i*10**4+a*1000+b*100+c*10+e
    for a, b, c in I.combinations(range(N), 3): yield 2*10**6+a*100+b*10+c
    for a, b, c in I.combinations(range(N), 3):
        for p in range(a+1, c):
            if p != b:
                for k in range(4): yield 3*10**6+k*10**4+a*1000+b*100+c*10+p
    for t in I.combinations(range(N), 5):
        for s in I.product((0, 1), repeat=3):
            v = [t[0]]+[m for m, x in zip(t[1:4], s) if not x]+[t[4]]+[m for m, x in zip(t[1:4], s) if x][::-1]
            yield 4*10**6+int(''.join(map(str, v)))
def solve(cadical, options):
    cs = list(codes()); num = {}; inv = [None]; cnf = []
    for c in cs:
        for x, _ in lits(c):
            if x not in num: num[x] = len(inv); inv.append(x)
        cnf.append([num[x]*(1 if s else -1) for x, s in lits(c)])
    with tempfile.TemporaryDirectory() as D:
        f, g = os.path.join(D, 'a.cnf'), os.path.join(D, 'a.lrat')
        with open(f, 'w') as h: h.write(f"p cnf {len(num)} {len(cnf)}\n"); h.writelines(' '.join(map(str, c))+' 0\n' for c in cnf)
        subprocess.run([cadical, '-q', '--lrat', '--no-binary', *options, f, g], stdout=subprocess.DEVNULL)
        C = {i+1: frozenset(lits(c)) for i, c in enumerate(cs)}; chains = {}; last = None
        for ln in open(g):
            w = ln.split()
            if w[1] == 'd': continue
            k = w.index('0'); goal = [int(x) for x in w[1:k]]; hints = [int(x) for x in w[k+1:-1]]
            true = {(inv[abs(x)], x < 0) for x in goal}; trail = []; conflict = None              # the goal is false
            for h in hints:
                rest = [l for l in C[h] if (l[0], not l[1]) not in true]
                if not rest: conflict = h; break
                assert len(rest) == 1
                if rest[0] not in true: true.add(rest[0]); trail.append((rest[0], h))
            R = set(C[conflict]); chain = [conflict]
            for l, h in reversed(trail):
                if (l[0], not l[1]) in R: R.remove((l[0], not l[1])); R |= C[h]-{l}; chain.append(h)
            i = int(w[0]); C[i] = frozenset(R); chains[i] = chain
            if not R: last = i; break
    used = {last}
    for i in sorted(chains, reverse=True):
        if i in used: used.update(chains[i])
    A = [i for i in sorted(used) if i <= len(cs)]; B = [i for i in sorted(used) if i > len(cs)]
    new = {i: j for j, i in enumerate(A+B)}
    return [cs[i-1] for i in A], [[new[x] for x in chains[i]] for i in B]
def chunks(name, typ, items, k, doc):
    parts = [items[i:i+k] for i in range(0, len(items), k)]; out = []
    for j, p in enumerate(parts): out.append(f"def {name}{j} : List {typ} := [\n"+wrap(p)+"]\n")
    return '\n'.join(out)+f"\n/-- {doc} -/\ndef {name} : List {typ} :=\n  "+wrap([f"{name}{j}" for j in range(len(parts))], ' ++')[2:]+"\n"
def wrap(items, sep=','):
    lines = []; cur = ' '
    for i, x in enumerate(items):
        s = ' '+str(x)+(sep if i+1 < len(items) else '')
        if len(cur)+len(s) > 99: lines.append(cur); cur = ' '
        cur += s
    return '\n'.join(lines+[cur])
if __name__ == '__main__':
    best = None
    for o in ([], ['--sat'], ['--plain'], ['--reverse=1'], ['--plain', '--reverse=1'], ['--sat', '--reverse=1', '--phase=0'], ['--phase=0'], ['--plain', '--phase=0'], ['--sat', '--phase=0']):
        A, B = solve(sys.argv[1], o); size = len(A)+sum(map(len, B)); print(o, len(A), 'clauses', len(B), 'steps', sum(map(len, B)), 'references')
        if best is None or size < best[0]: best = (size, A, B)
    _, A, B = best
    text = f'''/-!
# The resolution proof for Harborth's theorem

This file was written by `harborth_data.py`. The numbers in `clauses` stand for {len(A)} clauses, see
`Spread.Harborth.lits`. Each list in `steps` describes how a new clause is obtained: start with the
clause whose number comes first and resolve it with the others, one after the other. The clauses are
numbered from 0 in the order in which they appear. The last one is empty. All this is checked by
the kernel of Lean in `Harborth.lean`.
-/

namespace Spread.Harborth

{chunks('clauses', 'Nat', A, 300, 'The clauses which are used.')}
{chunks('steps', '(List Nat)', B, 60, 'The resolution steps.')}
end Spread.Harborth
'''
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, 'Spread', 'HarborthData.lean'), 'w', encoding='utf-8', newline='\n') as f: f.write(text)
    print('chosen:', len(A), 'clauses,', len(B), 'steps,', sum(map(len, B)), 'references,', len(text), 'characters')
