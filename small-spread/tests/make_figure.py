# Figure 1 of spread.tex: 25 points, strips with g = 5 points each, a 4-hole in every strip.
# Every 5 points in general position contain a 4-hole, so the picture shows the pattern "4-holes", type (5,1).
import math, itertools, random
def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def hull(P):
    P=sorted(P); lo=[]; up=[]
    for p in P:
        while len(lo)>1 and orient(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(up)>1 and orient(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
def hole4(B):
    best=None
    for q in itertools.combinations(B,4):
        H=hull(q)
        if len(H)<4: continue
        rest=[p for p in B if p not in q]
        if any(all(orient(H[i],H[(i+1)%4],p)>0 for i in range(4)) for p in rest): continue
        a=abs(sum(H[i][0]*H[(i+1)%4][1]-H[i][1]*H[(i+1)%4][0] for i in range(4)))/2
        if best is None or a>best[0]: best=(a,H)
    return best[1]
random.seed(20)
P=[(round(x+random.uniform(-.33,.33),2),round(y+random.uniform(-.33,.33),2)) for x in range(5) for y in range(5)]
assert all(orient(*t)!=0 for t in itertools.combinations(P,3))
th=math.radians(20); u=(math.cos(th),math.sin(th)); v=(-u[1],u[0])
pr=lambda p:p[0]*u[0]+p[1]*u[1]
S=sorted(P,key=pr); out=[]
lo,hi=-1.1,4.6
for i in range(5):
    B=S[5*i:5*i+5]; a,b=pr(B[0]),pr(B[-1])
    c=[(a*u[0]+t*v[0],a*u[1]+t*v[1]) for t in (lo,hi)]+[(b*u[0]+t*v[0],b*u[1]+t*v[1]) for t in (hi,lo)]
    out.append(r'\fill[black!10] '+' -- '.join('(%.3f,%.3f)'%q for q in c)+' -- cycle;')
    out.append(r'\draw[black!45,thin] (%.3f,%.3f) -- (%.3f,%.3f) (%.3f,%.3f) -- (%.3f,%.3f);'%(c[0]+c[1]+c[2]+c[3]))
    H=hole4(B)
    assert all(not all(orient(H[k],H[(k+1)%4],p)>0 for k in range(4)) for p in P if p not in H)   # empty in P as well
    out.append(r'\draw[thick,fill=blue!18] '+' -- '.join('(%.2f,%.2f)'%q for q in H)+' -- cycle;')
for p in P: out.append(r'\fill (%.2f,%.2f) circle (1.3pt);'%p)
q=(1.55,-1.45); out.append(r'\draw[->,thick] (%.3f,%.3f) -- (%.3f,%.3f) node[right] {$u$};'%(q+(q[0]+.9*u[0],q[1]+.9*u[1])))
print('\n'.join(out))
