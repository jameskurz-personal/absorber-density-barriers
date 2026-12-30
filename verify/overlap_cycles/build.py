from itertools import combinations,chain,count,product
from fractions import Fraction as Q
from collections import Counter,defaultdict
from math import gcd
import subprocess,sys
from random import Random
flat=chain.from_iterable
def points(es): return set(flat(es))
def gcdvec(es,r):
    return [gcd(*Counter(flat(combinations(sorted(e),i) for e in es)).values()) for i in range(r)]
def check(block,b,l,r):
    assert len(set(block))==len(block)==b and all(len(e)==r for e in block)
    hist=Counter(Counter(flat(block)).values())
    assert hist==+Counter({1:b*(r-2*l),2:b*l})
    for i,e in enumerate(block):
        assert all(len(e&block[j])==(l if (j-i)%b in (1,b-1) else 0) for j in range(i))
def build(r,l,b,mode,t=2):
    p=r-2*l; seq=count(); new=lambda n=l:tuple(next(seq) for _ in range(n))
    mk=lambda x,y:frozenset(x+y+new(p))
    ring=lambda X:[mk(a,b) for a,b in zip(X,X[1:]+X[:1])]
    motif=ring([new() for _ in range(b)])
    check(motif,b,l,r); gv=gcdvec(motif,r)
    assert gv==[b,2 if not p else 1]+[1]*(r-2)
    seq=count(); Z=[]; plus=[]; minus=[]; X=[]; E=[]
    if mode=='hard':
        old=[new() for _ in range(2*b)]; L=ring(old)
        pairs=list(zip(old,old[1:]+old[:1]))
        assert all(sum(bool(e&f) for f in L)==3 for e in L)
        if b<=7:
            assert all(len(points(es))>b*(r-l) for es in combinations(L,b))
    elif p:
        assert mode=='overlap'
        # x and y alternate, giving repeated ports, equal chain ends and a shared core
        x,y=new(),new()
        tail=new(p+3); pad=list(combinations(tail,p)); pairs=[]; L=[]
        for i in range(b):
            a,d=(x,y) if i%2==0 else (y,x)
            if i>=len(pad):
                d=d[1:]+(tail[-1],)
                w=tuple(tail[:p])
            else:w=pad[i]
            pairs.append((a,d)); L.append(frozenset(a+d+w))
    else:
        # Two disconnected components in the bundle graph may meet as point sets.
        a=[new() for _ in range(b)]; d=[new() for _ in range(b)]
        if l>1:d[0]=(a[0][0],)+d[0][1:]
        L=ring(a)+ring(d)
    roots=points(L)
    assert len(set(L))==len(L) and all(len(e)==r for e in L)
    assert all(x%y==0 for x,y in zip(gcdvec(L,r),gv))
    if p:
        K=((l+1)//2)*b
        for j,(u,v) in enumerate(pairs):
            X.append(u); E.append(L[j]); w=pairs[(j+1)%len(L)][0]
            tape=v+new(2*K-l)+w
            for q in range(0,2*K,2):
                a=tape[q:q+l+2]; H=[a[1:-1]]+[new() for _ in range(b-1)]
                B=[frozenset(H[i]+H[(i+1)%b]+(a[:1]+new(p-1) if i==0 else a[-1:]+new(p-1) if i==b-1 else new(p))) for i in range(b)]
                Z.append(B);X+= [a[:l]]+H[1:]; E+=B
    else:
        centre=new(); X=[]; E=[]
        for O in ([old] if mode=='hard' else [a,d]):
            # Euler splice at centre, junction, representative
            J=new(); h=b//2
            def two(u,v):return [u]+[new() for _ in range(h-1)]+[v]+[new() for _ in range(b-1-h)]
            D=two(centre,J); C=two(J,O[0])
            Z.extend([ring(D),ring(C)])
            X+=D[:h]+C[:h]+O+C[h:]+D[h:]
        E=ring(X)
    assert Counter(E)==Counter(L+list(flat(Z)))
    M=len(X); assert M==len(E) and M%b==0 and M>=2*b
    assert all(len(set(X[i-1]+X[i]))==2*l and set(X[i-1]+X[i])<=E[i-1] for i in range(M))
    minus+=Z; A=list(flat(Z))
    for layer in range(t):
        shared=new() if layer==t-1 else None
        Y=[shared if shared and i%b==0 else new() for i in range(M)]
        F=ring(Y); A+=F
        def path(u,v,length):
            w=[u]+[new() for _ in range(length-1)]+[v]
            out=[mk(a,d) for a,d in zip(w,w[1:])]
            A.extend(out);return out
        if b==3:
            H=[new() for _ in X];next_edge={}
            for i in range(M):
                a,d,c,f=[path(H[i-1],z,1) for z in (X[i-1],X[i],Y[i-1],Y[i])]
                for v,e in zip((X[i-1],X[i],Y[i-1],Y[i]),(a,d,c,f)):next_edge[H[i-1],v]=e[0]
                plus.append([E[i-1]]+d+a);minus.append([F[i-1]]+f+c)
            B=ring(H);A+=B
            for V,blocks in ((X,minus),(Y,plus)):
                for i in range(M):blocks.append([mk0 for mk0 in (next_edge[(H[i-1],V[i])],next_edge[(H[i],V[i])],B[i-1])])
        else:
            al=(b+2)//4; ph=(b+3)//4; be=b-al-ph; ga=be-1
            I=[new() for _ in X]; O=[new() for _ in X]
            P=[[path(u,v,al) for u,v in zip(I,U)] for U in (X,Y)]
            Qs=[[path(u,v,ph) for u,v in zip(O,U)] for U in (X,Y)]
            for i in range(M):
                B=path(I[i],O[i],be); G=path(O[i-1],I[i],ga)
                for j,(blocks,cyc) in enumerate(((plus,E),(minus,F))):
                    blocks.append([cyc[i-1]]+P[j][i][::-1]+G[::-1]+Qs[j][i-1])
                    blocks.append(P[1-j][i][::-1]+B+Qs[1-j][i])
        X,E=Y,F
    plus.extend(E[i:i+b] for i in range(0,M,b))
    assert len(set(A+L))==len(A+L) and all(e-roots for e in A)
    assert Counter(flat(plus))==Counter(A+L) and Counter(flat(minus))==Counter(A)
    for block in plus+minus: check(block,b,l,r)
    # Both codegree divisibilities follow blockwise. Check the nontrivial entries directly too.
    for es in (A,A+L):
        assert len(es)%b==0 and (p or all(d%2==0 for d in Counter(flat(es)).values()))
    V=points(A)-roots; ids={v:i for i,v in enumerate(sorted(roots)+sorted(V))}
    data=f'{len(A)} {len(ids)} {r} {len(roots)}\n'+'\n'.join(' '.join(str(ids[v]) for v in e) for e in A)
    res=subprocess.check_output(['./cuts'],input=data,text=True).split()
    dr,dm=map(Q,res[:2]); D=Q(b,b*(r-l)-2*l); full=Q(len(A),len(V))
    assert full<=dr<=dm<=D*(1+Q((2 if b==3 else 1)*(r+1),b*t))
    if mode=='hard':assert dr>D
    print(r,l,b,mode,t,len(A),len(V),full,D,dr,dm,dm<=D*Q(65,64),flush=True)
if __name__=='__main__':
    for r in range(2,8):
        if len(sys.argv)>1 and r!=int(sys.argv[1]):continue
        for l in range(1,r//2+1):
            for b in range(3,7):
                for mode in ['overlap','hard']:build(r,l,b,mode)
    if len(sys.argv)>1 and int(sys.argv[1])!=8:sys.exit()
    build(5,2,3,'overlap',8)
    for r,l,b in [(4,2,13),(6,3,7),(7,3,7)]:
        build(r,l,b,'hard')
