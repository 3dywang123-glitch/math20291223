# The identities of Garcia, formula (3) of the paper, with the definitions used in lean/Spread/Garcia.lean
# (hypotheses garcia3 and garcia4 of corollary_2b):
#   X3 = n^2 - 5n + v + 4 + #generated 3-holes,   X4 = n^2/2 - 7n/2 + v + 3 + #generated 4-holes,
# where the corner of a 5-hole is its leftmost point, the lower one if there are two (IsCorner).
#
#   python garcia_lean.py SEED N      N random point sets with 3 to 11 points; exact integer arithmetic
import sys, random, itertools
sys.stdout.reconfigure(encoding="utf-8")
def det(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
def genpos(P): return all(det(a,b,c) != 0 for a,b,c in itertools.combinations(P,3))
def in_tri(p, t):
    a,b,c = t; s = [det(a,b,p), det(b,c,p), det(c,a,p)]
    return all(x>0 for x in s) or all(x<0 for x in s)
def convex_pos(S):
    return not any(in_tri(p,t) for p in S for t in itertools.combinations([q for q in S if q!=p],3))
def in_hull(p, S): return any(in_tri(p,t) for t in itertools.combinations(S,3))
def holes(P,k):
    out=[]
    for S in itertools.combinations(P,k):
        if convex_pos(S) and not any(in_hull(p,S) for p in P if p not in S): out.append(frozenset(S))
    return out
def corner(H):
    res=[]
    for p in H:
        if not all(r==p or p[0]<r[0] or (p[0]==r[0] and p[1]<r[1]) for r in H): continue
        for q in H:
            if q==p or not all(r in (p,q) or det(p,q,r)>0 for r in H): continue
            for q2 in H:
                if q2==p or not all(r in (p,q2) or det(p,r,q2)>0 for r in H): continue
                res.append((p,q,q2))
    return res
def test(P):
    n=len(P); h3=holes(P,3); h4=holes(P,4); h5=holes(P,5)
    g3,g4=set(),set()
    for H in h5:
        c=corner(H); assert len(c)==1 and c[0][1]!=c[0][2]
        p,q,q2=c[0]; g3.add(H-{q,q2}); g4.add(H-{q}); g4.add(H-{q2})
    v=sum(1 for p in P if not in_hull(p,[q for q in P if q!=p]))
    assert g3<=set(h3) and g4<=set(h4)
    return (len(h3)==n*n-5*n+v+4+len(g3)) and (2*len(h4)==n*n-7*n+2*v+6+2*len(g4)), len(g3), len(g4)
rng=random.Random(int(sys.argv[1])); trials=int(sys.argv[2]); bad=0; ties=0; tot=0; nz=0
while tot<trials:
    n=rng.randint(3,11); R=rng.choice([6,8,12,40,1000])
    P=[]
    for _ in range(400):
        if len(P)==n: break
        q=(rng.randint(0,R),rng.randint(0,R))
        if q not in P and all(det(a,b,q)!=0 for a,b in itertools.combinations(P,2)): P.append(q)
    if len(P)<3: continue
    ok,a,b=test(P); tot+=1; bad+=not ok; nz+=a>0; ties+=len({p[0] for p in P})<len(P)
print("seed",sys.argv[1],"sets",tot,"failures",bad,"with generated holes",nz,"with equal x-coordinates",ties)
