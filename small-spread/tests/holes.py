# Independent verifier. A k-set is a k-hole iff ALL its triangles are empty, so k-holes are the
# k-cliques of the 3-uniform hypergraph of empty triangles. Integer coordinates, exact orientation.
import sys, math, random, itertools
sys.stdout.reconfigure(encoding="utf-8")
def setup(P):
    n=len(P); L=[[0]*n for _ in range(n)]
    for a in range(n):
        ax,ay=P[a]
        for b in range(n):
            if a==b: continue
            bx,by=P[b]; dx,dy=bx-ax,by-ay; m=0
            for c in range(n):
                if c==a or c==b: continue
                s=dx*(P[c][1]-ay)-dy*(P[c][0]-ax)
                if s==0: raise ValueError("collinear")
                if s>0: m|=1<<c
            L[a][b]=m
    return L
def inside(L,a,b,c):
    if not (L[a][b]>>c)&1: b,c=c,b
    return L[a][b]&L[b][c]&L[c][a]
def holes(P,kmax=6):
    """dict k -> list of k-holes (sorted tuples)"""
    n=len(P); L=setup(P); E=[[0]*n for _ in range(n)]
    for a,b,c in itertools.combinations(range(n),3):
        if inside(L,a,b,c)==0:
            for i,j,k in ((a,b,c),(a,c,b),(b,c,a)): E[i][j]|=1<<k; E[j][i]|=1<<k
    out={k:[] for k in range(3,kmax+1)}
    def rec(S,C):
        k=len(S)
        if k>=3: out[k].append(S)
        if k==kmax: return
        while C:
            c=(C&-C).bit_length()-1; C&=C-1
            D=C
            for s in S: D&=E[s][c]
            rec(S+(c,),D)
    for a in range(n):
        for b in range(a+1,n):
            rec((a,b),E[a][b]>>(b+1)<<(b+1))
    return out,L
def dist(p,q): return math.hypot(p[0]-q[0],p[1]-q[1])
def diam(P,S): return max(dist(P[i],P[j]) for i,j in itertools.combinations(S,2))
def longest(P,S): return max(itertools.combinations(S,2),key=lambda e:dist(P[e[0]],P[e[1]]))

def sample(kind,n,rng):
    R=10**6
    while True:
        if kind=="disc":
            Q=[]
            while len(Q)<n:
                x,y=rng.uniform(-1,1),rng.uniform(-1,1)
                if x*x+y*y<1: Q.append((x,y))
        elif kind=="grid":                         # dense: jittered hexagonal patch
            k=int(math.sqrt(n))+3; H=[(i+0.5*(j%2),j*math.sqrt(3)/2) for i in range(-k,k) for j in range(-k,k)]
            H.sort(key=lambda p:p[0]**2+p[1]**2); Q=[(x+rng.uniform(-.15,.15),y+rng.uniform(-.15,.15)) for x,y in H[:n]]
        elif kind=="clusters":
            c=max(2,n//15); C=[(rng.uniform(0,1),rng.uniform(0,1)) for _ in range(c)]
            Q=[(C[i%c][0]+rng.gauss(0,.01),C[i%c][1]+rng.gauss(0,.01)) for i in range(n)]
        elif kind=="flat": Q=[(i+rng.uniform(-.2,.2),rng.uniform(0,1.5)) for i in range(n)]
        elif kind=="horton":                       # Horton-like set, vertical order by bit reversal
            b=max(1,(n-1).bit_length()); Q=[]
            for i in range(n):
                y=0.0
                for j in range(b): y+=((i>>j)&1)*(3.0**(b-j))
                Q.append((i+rng.uniform(-1e-4,1e-4),y*2e-4))
        elif kind=="gridH":                        # square grid, tiny perturbation (few holes)
            k=math.isqrt(n-1)+1; Q=[(i+rng.uniform(-1e-3,1e-3),j+rng.uniform(-1e-3,1e-3)) for i in range(k) for j in range(k)][:n]
        s=max(max(abs(x),abs(y)) for x,y in Q); P=[(round(x/s*R*100),round(y/s*R*100)) for x,y in Q]
        if len(set(P))==n:
            try: setup(P)
            except ValueError: continue
            return P
def interior_counts(P,L): return {t:inside(L,*t).bit_count() for t in itertools.combinations(range(len(P)),3)}

def check(P,fam,g,h,rng,tag,stat):
    """fam: list of index tuples = L(P). Tests Thm 4, 5, 9 and the single-direction inequalities of the proof."""
    n=len(P); D=diam(P,range(n)); mn=min(dist(P[i],P[j]) for i,j in itertools.combinations(range(n),2)); Del=D/mn
    m=n//g; ds=[diam(P,S) for S in fam]; es=[longest(P,S) for S in fam]
    r4=sum(D/d for d in ds)/(2*h/math.pi*m*m); stat["T4"]=min(stat.get("T4",9e9),r4); assert r4>=1,(tag,"T4",r4)
    r9=len(fam)/(h*m**4/(4*math.pi**2*n*Del**2)); stat["T9"]=min(stat.get("T9",9e9),r9); assert r9>=1,(tag,"T9")
    for _ in range(4):                              # Theorem 5 with random Z and rho
        z=rng.randrange(0,m); Z=set(rng.sample(range(n),z)); Q=[i for i in range(n) if i not in Z]; DQ=diam(P,Q)
        rho=DQ*10**rng.uniform(-3,0)
        E=sum(1/d for d in (dist(P[i],P[j]) for i,j in itertools.combinations(Q,2)) if d<=rho)
        rhs=h*rho*(2*(m-z)**2/(math.pi*DQ)-E); lhs=sum(1 for S,d in zip(fam,ds) if d>rho and not Z.intersection(S))
        assert lhs>=rhs-1e-9,(tag,"T5",lhs,rhs)
        if rhs>0: stat["T5"]=min(stat.get("T5",9e9),lhs/rhs); stat["T5n"]=stat.get("T5n",0)+1
        # single direction: Lemma 7, (mono), (sum), and the inequality before taking expectations
        th=rng.uniform(0,math.pi); u=(math.cos(th),math.sin(th)); pr=[p[0]*u[0]+p[1]*u[1] for p in P]
        o=sorted(range(n),key=lambda i:pr[i]); bl=[o[i*g:(i+1)*g] for i in range(m)]; bl=[b for b in bl if not Z.intersection(b)]
        assert len(bl)>=m-z; W=[pr[b[-1]]-pr[b[0]] for b in bl]; assert sum(W)<=DQ*(1+1e-12)
        w=2*DQ/(m-z); f=lambda x:max(0.0,1-x/w)
        s1=sum(f(x) for x in W); assert s1>=m-z-DQ/w-1e-9
        fs=[set(b) for b in bl]; short=0; nh=0; rhs2=0.0; used=set()
        for b,x in zip(fs,W):
            mem=[k for k,S in enumerate(fam) if b.issuperset(S)]
            assert len(mem)>=h,(tag,"type",len(mem),h); mem=mem[:h]; nh+=h
            for k in mem:
                i,j=es[k]; assert f(x)<=f(abs(pr[i]-pr[j]))+1e-12; assert k not in used; used.add(k)
        big=sum(f(abs(pr[i]-pr[j])) for (i,j),d,S in zip(es,ds,fam) if d>rho and not Z.intersection(S))
        sm=sum(f(abs(pr[i]-pr[j])) for i,j in itertools.combinations(Q,2) if dist(P[i],P[j])<=rho)
        assert h*(m-z-DQ/w)<=big+h*sm+1e-9,(tag,"pre-expectation")
        stat["dir"]=stat.get("dir",0)+1
if __name__=="__main__":
    seed=int(sys.argv[1]); mode=sys.argv[2]; rng=random.Random(seed); stat={}; N=0
    kinds=["disc","grid","clusters","flat","horton","gridH"]
    if mode=="six":                                 # 6-holes with g=30: n=60,75,90
        for kind in kinds:
            for n in (60,90):
                P=sample(kind,n,rng); H,L=holes(P); N+=1; check(P,H[6],30,1,rng,(kind,n,"6"),stat.setdefault("6-holes",{}))
                check(P,H[5],10,1,rng,(kind,n,"5"),stat.setdefault("5-holes",{}))
    if mode=="small":                               # 3,4,5-holes with best known h_k(10)
        for rep in range(4):
            for kind in kinds:
                n=rng.choice([20,30,37,40]); P=sample(kind,n,rng); H,L=holes(P,5); N+=1
                for k,g,h in ((3,10,58),(3,5,7),(4,10,23),(4,5,1),(5,10,1)): check(P,H[k],g,h,rng,(kind,n,k,g),stat.setdefault(f"{k}-holes ({g},{h})",{}))
    if mode=="colour":                              # c colours, triangles with <= s interior points
        for rep in range(3):
            for kind in kinds:
                n=rng.choice([27,39,45]); P=sample(kind,n,rng); L=setup(P); ic=interior_counts(P,L); N+=1
                for c,s,g in ((2,0,9),(3,1,13)):
                    for how in ("random","x-order","few"):
                        col=[rng.randrange(c) for _ in range(n)]
                        if how=="x-order":
                            for r,i in enumerate(sorted(range(n),key=lambda i:P[i])): col[i]=r%c
                        if how=="few":              # local search for a colouring with few such triangles
                            tr=[t for t,v in ic.items() if v<=s]; by=[[] for _ in range(n)]
                            for t in tr:
                                for i in t: by[i].append(t)
                            for _ in range(400):
                                i=rng.randrange(n); cost=[]
                                for q in range(c):
                                    col[i]=q; cost.append(sum(1 for t in by[i] if col[t[0]]==col[t[1]]==col[t[2]]))
                                col[i]=min(range(c),key=lambda q:(cost[q],rng.random()))
                        fam=[t for t,v in ic.items() if v<=s and col[t[0]]==col[t[1]]==col[t[2]]]
                        check(P,fam,g,1,rng,(kind,n,c,how),stat.setdefault(f"{c} colours, <= {s} inside, g={g}",{}))
    print(f"mode {mode} seed {seed}: {N} sets, 0 failures")
    for k,v in stat.items(): print("   ",k,{a:(round(b,2) if isinstance(b,float) else b) for a,b in v.items()})
