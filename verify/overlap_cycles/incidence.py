from build import check, points, gcdvec
from itertools import combinations,product,chain,count
from collections import Counter,defaultdict
from random import Random
from fractions import Fraction as Q
rng=Random(8122)
class Sets:
    def __init__(self,n):self.p=list(range(n));self.c=n
    def find(self,a):
        while a!=self.p[a]:a=self.p[a]
        return a
    def join(self,x,y):
        a,b=self.find(x),self.find(y)
        if a!=b:self.p[a]=b;self.c-=1
def countarcs(P,N,E,r,l,b):
    n=len(E); arcs=Sets(r*n); deg=[0]*(r*n); pos=[set(),set()]
    for s,D in enumerate((P,N)):
        assert sorted(chain.from_iterable(D))==list(range(n))
        for block in D:
            check([E[i] for i in block],b,l,r)
            for j,y in enumerate(block):
                x=block[j-1]
                for v in E[x]&E[y]:
                    a,c=[i*r+sorted(E[i]).index(v) for i in (x,y)]
                    assert a not in pos[s] and c not in pos[s]
                    pos[s].update([a,c]);arcs.join(a,c);deg[a]+=1;deg[c]+=1
    z=arcs.c-len({arcs.find(i) for i in range(n*r) if deg[i]<2})
    assert len(points(E))<=arcs.c==(r-2*l)*n+z
    assert all(len(S)==2*l*n for S in pos)
    for i in range(n):
        diff=[list((pos[s]-pos[1-s])&set(range(i*r,(i+1)*r))) for s in range(2)]
        assert len(diff[0])==len(diff[1])
        rng.shuffle(diff[1])
        for a,c in zip(*diff):arcs.join(a,c)
    Z=arcs.c-deg.count(0)
    assert z<=Z and b*Z+2*l*n<=b*l*(n+2)
def sharp(r,l,b):
    seq=count();u=lambda k:tuple(next(seq) for _ in range(k))
    lab=defaultdict(lambda:u(l)); idx={};E=[]
    def edge(a,d):
        key=frozenset([a,d])
        if key not in idx:
            idx[key]=len(E);E.append(frozenset(lab[a]+lab[d]+u(r-2*l)))
        return idx[key]
    if b==3:
        P=[];N=[]
        for bits in product(range(2),repeat=3):
            v=list(enumerate(bits))
            [P,N][sum(bits)%2].append([edge(v[i-1],v[i]) for i in range(3)])
    else:
        paths=[]
        for j,k in enumerate((2,b-2,2,b-2)):
            v=['U']+[(j,i) for i in range(k-1)]+['V']
            paths.append([edge(v[i],v[i+1]) for i in range(k)])
        C=lambda i,j:paths[i]+paths[j][::-1]
        P=[C(0,1),C(2,3)];N=[C(0,3),C(2,1)]
    B=Sets(len(E))
    for D in P+N:
        for i in D:B.join(i,D[0])
    assert B.c==1 and len(set(E))==len(E)
    assert b*(len(points(E))-2*l)==(b*(r-l)-2*l)*len(E)
    countarcs(P,N,E,r,l,b)
def randomarcs(r,l,b):
    # Abstract incidence systems with two copies on each side. Extra identifications may make
    # an invalid trade, so these test only the arc inequality, without claiming realizability.
    n=2*b; P=list(range(n));N=P[:]
    while set(N[:b]) in (set(P[:b]),set(P[b:])):rng.shuffle(N)
    a=Sets(n*r); used=[]
    for D in (P,N):
        port=[rng.sample(range(i*r,(i+1)*r),2*l) for i in D];used.append(set(chain.from_iterable(port)))
        for i in range(n):
            for x,y in zip(port[i][:l],port[i-1 if i%b else i+b-1][l:]):a.join(x,y)
    A,C=used; z=a.c-len({a.find(i) for i in range(n*r) if i not in A&C})
    assert a.c==(r-2*l)*n+z
    for i in range(n):
        local=set(range(i*r,(i+1)*r))
        assert len(local&A)==len(local&C)==2*l
        x=list(local&(A-C));y=list(local&(C-A));rng.shuffle(x)
        for j,k in zip(x,y):a.join(j,k)
    Z=a.c-(n*r-len(A|C))
    assert z<=Z<=l*(n+2)-4*l
    return len(A-C),Z-z
for b in range(3,10001):
    if b>=4:
        j=(b+2)//4;f=(b+3)//4;h=b-j-f
        A,F,B,C=[b-2*x for x in [j,f,h,h-1]]
        q=b//4
        assert min(j,f,h-1,A,F)>=1
        assert (A,F,B,C)==[(2*q,2*q,0,2),(2*q+1,2*q-1,1,3),(2*q,2*q,2,4),(2*q+1,2*q+1,1,3)][b%4]
        d=0 if b%4==1 else (B+C)//2
        assert 2*A-1+d==2*F-1+B+C-d==b and A+F>=4
        assert min(A-1+(0 if b%4==1 else C//2),F-1+(C if b%4==1 else C//2))>=1
print('charge table b=4..10000 OK')
n=0;extra=0;diff=0
for r in range(2,8):
    for l in range(1,r//2+1):
        for b in (3,4,5,6,7,13):
            sharp(r,l,b);n+=1
            for _ in range(200):
                d,z=randomarcs(r,l,b);diff+=d>0;extra+=z>0
print('sharp',n,'abstract',200*n,'unmatched',diff,'extra cycles',extra)
E=[frozenset(3*a+d for a,d in product(range(3),repeat=2) if a!=i and d!=j) for i,j in product(range(3),repeat=2)]
countarcs([[3*i+j for j in range(3)] for i in range(3)],[[3*i+j for i in range(3)] for j in range(3)],E,4,2,3)
assert len(set(E))==9 and len(points(E))==9 and min(len(x&y) for x,y in combinations(E,2))==1
print('K33 trade: 9,9, non-expanded')
for l in [2,3,4]:
    b=6*l+1;r=2*l
    L=[frozenset(tuple(sorted((i,(i+d)%b))) for d in range(-l,l+1) if d) for i in range(b)]
    assert len(set(L))==b and all(len(e)==r for e in L)
    assert len(points(L))==l*b and set(Counter(chain.from_iterable(L)).values())=={2}
    assert max(len(e&f) for e,f in combinations(L,2))==1
    assert gcdvec(L,r)==[b,2]+[1]*(r-2)
    S=set(range(r));parts=[(set(x),S-set(x)) for x in combinations(range(r),l) if 0 in x]
    for U,V in combinations(parts,2):
        assert all(a&d for a in U for d in V)
    assert Q(3,3*l-1)>Q(b,l*(b-2))
    print('obstruction',r,l,b,Q(3,3*l-1),Q(b,l*(b-2)))
