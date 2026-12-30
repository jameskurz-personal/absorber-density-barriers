from build import *
def fix(l,b):
    # A separate parity repair. Root points are the edges of a cyclic 2l-regular graph.
    s=count()
    def new(n=l):return frozenset(next(s) for _ in range(n))
    n=max(b,2*l+1);n+=(-n)%b
    G={tuple(sorted((i,(i+j)%n))) for j in range(1,l+1) for i in range(n)}
    ids={e:next(s) for e in sorted(G)}
    L=[frozenset(x for e,x in ids.items() if i in e) for i in range(n)]
    assert gcdvec(L,2*l)==[n,2]+[1]*(2*l-2)
    R=points(L); H=sorted(new());V=new(l-1)
    P=[];N=[];A=[]
    def add(a,d,c,f):
        e=a|d
        assert e==c|f and len(e)==2*l and all(len(u)==l for u in (a,d,c,f))
        A.append(e);P.append((a,d));N.append((c,f))
    for e in L:
        z=sorted(e);P.append((frozenset(z[:l]),frozenset(z[l:])))
    for a,_ in list(P)+[(d,None) for _,d in P]:
        for j,x in enumerate(sorted(a)):
            u=a-{x};y=H[j];w=new(l-1)
            for v in (u,V):add(v|{x},w|{y},v|{y},w|{x})
            a=u|{y}
        assert a==set(H)
    odd=lambda B:{u for u,d in Counter(flat(B)).items() if d%2}
    O=sorted(odd(P),key=sorted);assert set(O)==odd(N) and not len(O)%2
    for a,d in zip(O[::2],O[1::2]):
        c=new();add(a,c,a,c);add(c,d,c,d)
    C=[new() for _ in range(3+(-len(N)-3)%b)]
    for a,d in zip(C,C[1:]+C[:1]):add(a,d,a,d)
    assert all(e-R for e in A) and len(set(L+A))==len(L+A)
    for B,E in [(N,A),(P,L+A)]:
        assert not odd(B) and len(B)%b==0 and Counter(a|d for a,d in B)==Counter(E)
    print(l,b,len(L),len(A),len(O),'even/simple')
for l in [2,3,4,5]:
    for b in [3,4,5,6,6*l+1]:fix(l,b)
