# Compares the results of the two sets of programs for Theorem 2.   python compare.py
#   tables/words_N*.txt    from words.cpp       ../runs/sig/N*.txt             from signotope.c
#   tables/windows_*.txt   from windows.cpp     ../runs/sig/dp8.txt, dp9.txt   from windp.c
import glob, os
here = os.path.dirname(os.path.abspath(__file__)); old = os.path.join(here, '..', 'runs', 'sig')
def minimal(S): return {p for p in S if not any(q != p and q[0] <= p[0] and q[1] <= p[1] and q[2] <= p[2] for q in S)}
ok = True
for n in range(3, 10):
    S = set(); c = 0
    for ln in open(os.path.join(here, 'tables', f'words_N{n}.txt')):
        a = ln.split()
        if a[0] == 'N': c = int(a[3])
        else: S.add(tuple(map(int, a)))
    R = set(); c1 = 0
    for f in glob.glob(os.path.join(old, f'N{n}*.txt')):
        for ln in open(f):
            a = ln.split()
            if a[0] == 'P': R.add(tuple(map(int, a[1:])))
            elif a[0] == 'N': c1 += int(a[3])
    same = c == c1 and minimal(S) == minimal(R); ok &= same
    print(f"N = {n}: {c} signotopes, {len(S)} triples (T,A,B), {len(minimal(S))} minimal ones;", "both programs agree" if same else "DIFFERENT")
def table(f): return {tuple(map(int, ln.split()[:3])): tuple(map(int, ln.split()[3:])) for ln in open(f) if ln.strip()}
for W in (8, 9):
    a, b = table(os.path.join(here, 'tables', f'windows_{W}.txt')), table(os.path.join(old, f'dp{W}.txt')); same = a == b; ok &= same
    print(f"windows of {W} points: {len(a)} rows, N = {min(k[0] for k in a)}, ..., {max(k[0] for k in a)};", "both programs agree" if same else "DIFFERENT")
raise SystemExit(0 if ok else 1)
