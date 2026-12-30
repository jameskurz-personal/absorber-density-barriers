from itertools import combinations
from fractions import Fraction as Q
from random import Random
import subprocess
rng=Random(62455)
pack=[];want=[]
for _ in range(1000):
    n=rng.randrange(5,11);r=rng.randrange(2,min(6,n));k=rng.randrange(1,n)
    pool=[e for e in combinations(range(n),r) if max(e)>=k]
    E=rng.sample(pool,rng.randrange(1,min(30,len(pool))+1))
    pack.append(f'{len(E)} {n} {r} {k}\n'+'\n'.join(' '.join(map(str,e)) for e in E))
    masks=[sum(1<<v for v in e) for e in E];d=o=Q(0)
    for W in range(1<<n):
        if bin(W).count('1')<r:continue
        c=sum(W&e==e for e in masks)
        if c:d=max(d,Q(c,bin(W>>k).count('1')))
        if c>1:o=max(o,Q(c-1,bin(W).count('1')-r))
    want.append((d,max(d,o)))
for exe in ['./cuts','./fast/cuts']:
    lines=subprocess.check_output([exe],input='\n'.join(pack)+'\n',text=True).splitlines()
    assert len(lines)==len(want)
    for i,s in enumerate(lines):assert tuple(map(Q,s.split()[:2]))==want[i],(i,s,want[i])
    print(exe,len(lines),'matched; ordinary strictly dominant',sum(a<b for a,b in want))
