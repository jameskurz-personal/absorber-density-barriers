from itertools import combinations,permutations,product
from collections import Counter,defaultdict
from fractions import Fraction as Q
from random import Random
from math import gcd
rng=Random(937563)
def pair(a,b):return tuple(sorted((a,b)))
def ring(V):return [pair(x,y) for x,y in zip(V,V[1:]+V[:1])]
def gp(n,k):return ring(list(range(n)))+[pair(i,i+n) for i in range(n)]+[pair(i+n,(i+k)%n+n) for i in range(n)]
def girth(G,target):
    adj=defaultdict(set)
    for a,b in G: adj[a].add(b);adj[b].add(a)
    assert all(len(A)==3 for A in adj.values())
    cycles=set()
    def extend(P):
        for j in adj[P[-1]]:
            if j==P[0] and len(P)>2:cycles.add(tuple(sorted(ring(P))))
            elif j> P[0] and j not in P and len(P)<len(adj):
                if not cycles or len(P)<min(map(len,cycles)):extend(P+[j])
    for i in adj:extend([i])
    g=min(map(len,cycles)); C=[c for c in cycles if len(c)==g]
    d=Counter(e for c in C for e in c)
    assert set(d)==set(G) and len(set(d.values()))==1
    assert Q(2*len(G),g)==target
    print(len(adj),g,len(C),next(iter(d.values())),target)
for G,val in [(list(combinations(range(4),2)),4), (list(product(range(3),range(3,6))),Q(9,2)),(gp(4,1),6),(gp(5,2),6),([(i,7+(i+j)%7) for i in range(7) for j in (0,1,3)],7),(gp(10,2),12),(gp(8,3),8)]:girth(G,val)
# explicit bridge counterexample, w=1+5i, a..d=w+1..w+4
W=[];G=[]
for i in range(3):
    w=1+5*i; a,b,c,d=range(w+1,w+5)
    G+=[(0,w),(w,a),(w,b),(a,c),(a,d),(b,c),(b,d),(c,d)]
    W+=[[a,c,d],[b,c,d],[a,w,b,c]]*2
    z=1+5*((i+1)%3)
    W+=[[0,w,a,d,b,w,0,z,z+1,z+4,z+2,z]]
assert Counter(e for c in W for e in ring(c))==Counter(G*4)
assert all(c[i-2]!=c[i] for c in W for i in range(len(c)))
print('bridge',len(W),2*(len(G)-16+2))
# Local transition multigraph on copies of edges. Paired edge-ends at every graph vertex.
def transitions(G,l,exhaust=False):
    adj=defaultdict(list)
    for i,(a,b) in enumerate(G):adj[a].append(i);adj[b].append(i)
    ports={}
    for v,es in adj.items():
        assert len(es) in (2,3)
        for e in es:
            ids=list(range(e*2*l,(e+1)*2*l))
            if not exhaust:rng.shuffle(ids)
            ports[v,e]=ids
    def score():
        p=list(range(len(G)*2*l)); num=len(p)
        def root(i):
            while p[i]!=i:i=p[i]
            return i
        for v,es in adj.items():
            ix=Counter()
            for a,b in combinations(es,2):
                for _ in range(2*l//(len(es)-1)):
                    x,y=root(ports[v,a][ix[a]]),root(ports[v,b][ix[b]])
                    ix[a]+=1;ix[b]+=1
                    if x!=y:p[x]=y;num-=1
        assert num<=l*(len(G)-len(adj)+2)
        return num
    if not exhaust:return score()
    result=Counter()
    # Fix one end of each edge by relabelling, enumerate all permutations at other end.
    for tpl in product(permutations(range(2*l)),repeat=len(G)):
        for i,(_,w) in enumerate(G):ports[w,i]=[2*l*i+j for j in tpl[i]]
        result[score()]+=1
    print('exhaust',len(G),l,sum(result.values()),max(result))
for G in [[(0,1)]*2,[(0,1)]*3,[(0,1)]*2+[(0,2),(1,2)],list(combinations(range(4),2))]:
    for l in range(1,4 if len(G)==2 else 3 if len(G)<=4 else 2):transitions(G,l,True)
def bridgeless(G,n):
    for a in range(len(G)):
        reach={0}
        while True:
            prev=len(reach)
            for i,(x,y) in enumerate(G):
                if a!=i and (x in reach or y in reach):reach.update((x,y))
            if prev==len(reach):break
        if prev<n:return False
    return True
sample=set()
for n in range(6,17,2):
    for it in range(25):
        while True:
            v=list(range(n))*3;rng.shuffle(v);G=sorted(pair(x,y) for x,y in zip(v[::2],v[1::2]))
            if all(x!=y for x,y in G) and len(set(G))==len(G) and tuple(G) not in sample and bridgeless(G,n):break
        sample.add(tuple(G))
        for l in [1,2,3]:
            for _ in range(40):transitions(G,l)
print('bridgeless',len(sample),'coverings',len(sample)*120)
