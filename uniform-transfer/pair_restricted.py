"""Exact adjacent-pair weighting conditioned on cut masks; finite full-cone repair."""
from collections import Counter
from itertools import permutations,combinations
import gzip
import json
from pathlib import Path
import exact_replay as V

def edges(p,masks):
    k=len(p);n=sum(p);pairs=list(combinations(range(k),2))
    hist={pair:Counter() for pair in pairs}; count=0
    # Reversal identifies the orders with 1 immediately before 0 and after 0.
    # Fix the latter representative; the symmetric edge formula is unchanged.
    for seq in permutations(range(2,k)):
        order=(0,1)+seq
        if any(sum(((m>>order[t])^(m>>order[t-1]))&1 for t in range(k))>4 for m in masks):continue
        count+=1
        for i in range(k):
            gap=0
            for j in range(i+1,k):
                pair=tuple(sorted((order[i],order[j])))
                hist[pair][gap]+=1
                gap+=p[order[j]]
    if not count: raise ValueError(('empty restricted adjacent family',p,masks))
    E={}
    for (i,j),bins in hist.items():
        E[i,j]=V.coeff(n,[(t,x) for g,h in bins.items() for t,x in
                           ((g+p[i],h),(g+p[j],h),(g,-h),(g+p[i]+p[j],-h))])
    return 2*count,E

def discover(p):
    import generate as G
    k=len(p);n=sum(p);masks=()
    for _ in range(12):
        L,E=edges(p,masks);cert={};bad=[]
        for m in range(1,1<<(k-1)):
            v=V.coeff(n,[(sum(a for i,a in enumerate(p) if m>>i&1),-L)])
            for (i,j),e in E.items():
                if ((m>>i)^(m>>j))&1:v=[a+b for a,b in zip(v,e)]
            if m==3 or m.bit_count() in (1,k-1): assert not any(v)
            if any(v):
                witness=G.witness(n,tuple(v))
                if witness is None:bad.append(m)
                else:cert[str(m)]=witness
        if not bad:return [p,cert,masks,None]
        updated=tuple(sorted(set(masks).union(bad)))
        if updated==masks:break
        masks=updated
    raise ValueError(('unresolved',p,masks))

def replay(obj):
    p,cert,restrict,_=obj
    # Original replay enumerates all cycles. Forcing adjacency is equivalent
    # to two transitions on {0,1}; enforce this by explicit enumeration here.
    k=len(p);n=sum(p);hist={e:Counter() for e in combinations(range(k),2)}
    count=0
    for seq in permutations(range(1,k)):
        o=(0,)+seq
        if o[1]!=1 and o[-1]!=1:continue
        if any(sum(((m>>o[t])^(m>>o[t-1]))&1 for t in range(k))>4 for m in restrict):continue
        count+=1; pos={a:i for i,a in enumerate(o)}
        for (a,b),g in hist.items():
            start,end=sorted((pos[a],pos[b]))
            g[sum(p[x] for x in o[start+1:end])]+=1
    E={e:V.coeff(n,[(t,x) for g,h in bins.items() for t,x in
                    ((g+p[e[0]],h),(g+p[e[1]],h),(g,-h),(g+p[e[0]]+p[e[1]],-h))]) for e,bins in hist.items()}
    orig=V.cycle_edges
    try:
        V.cycle_edges=lambda p,r:(2*count,E)
        assert count and '3' not in cert
        return V.verify_case(tuple(p),{m:[den,[[j,2*w] for j,w in terms]] for m,(den,terms) in cert.items()},restrict)
    finally:V.cycle_edges=orig

if __name__=='__main__':
    p=(1,2,3,4,5,10,11,12,23)
    obj=discover(p)
    print(obj[2],replay(obj),flush=True)
    Path('pair-repaired-71.json.gz').write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode(),mtime=0))
