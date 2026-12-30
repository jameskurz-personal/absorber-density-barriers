from build import *
# Exercises partial overlap on both sides of the gap and an empty run. Use every seed, exact D*.
rng=Random(613)
n=0
for l in range(1,7):
  for p in [1,2]:
    for b in range(3,9):
      for overlap in range(l+1):
        seq=count();new=lambda k:tuple(next(seq) for _ in range(k));r=2*l+p
        X=new(l);Y=X[:overlap]+new(l-overlap);K=b*((l+1)//2);a=X+new(2*K-l)+Y
        roots=set(X+Y);E=[]
        for i in range(K):
            window=a[2*i:2*i+l+2];H=[window[1:-1]]+[new(l) for _ in range(b-1)];P=[window[:1]+new(p-1)]+[new(p) for _ in range(b-2)]+[window[-1:]+new(p-1)]
            block=[frozenset(H[j-1]+H[j]+P[j-1]) for j in range(b)]
            check(block,b,l,r);E+=block
        assert len(set(E))==len(E) and all(e-roots for e in E)
        ids={v:i for i,v in enumerate(sorted(roots)+sorted(points(E)-roots))}
        data=f'{len(E)} {len(ids)} {r} {len(roots)}\n'+'\n'.join(' '.join(str(ids[v]) for v in e) for e in E)
        res=subprocess.check_output(['./fast/cuts'],input=data,text=True).split()
        assert Q(res[1])<=Q(b,b*(r-l)-2*l)
        n+=1
print('chains',n)
