"""Exact restricted cyclic weights without factorial enumeration. Python integers only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from math import comb,factorial
import exact_replay as V

def compositions(total,runs):
    if runs==0:return int(total==0)
    return comb(total-1,runs-1) if total>=runs else 0

@lru_cache(None)
def binary_paths(start,end,z,o):
    Z=z+int(start==0)+int(end==0)
    O=o+int(start==1)+int(end==1)
    counts=[]
    for t in range(5):
        if end!=(start^(t%2)):counts.append(0);continue
        zero_runs=(t+1+int(start==0))//2
        one_runs=t+1-zero_runs
        counts.append(factorial(z)*factorial(o)*compositions(Z,zero_runs)*compositions(O,one_runs))
    return tuple(counts)

def restricted_edges(p,restrict,include_gaps=False):
    if not restrict:raise ValueError('this verifier requires at least one restriction')
    k=len(p);n=sum(p);r=len(restrict)
    labels=[sum(((m>>i)&1)<<h for h,m in enumerate(restrict)) for i in range(k)]
    types=sorted(set(labels)); index={t:i for i,t in enumerate(types)}
    @lru_cache(None)
    def spectrum(a,b,counts):
        if not any(counts):
            return {tuple(((a^b)>>h)&1 for h in range(r)):1}
        result=Counter()
        for h,m in enumerate(counts):
            if m==0:continue
            c=types[h];step=tuple(((a^c)>>v)&1 for v in range(r))
            rem=counts[:h]+(m-1,)+counts[h+1:]
            for tail,num in spectrum(c,b,rem).items():
                vector=tuple(x+y for x,y in zip(step,tail))
                if max(vector)<=4:result[vector]+=m*num
        return dict(result)
    @lru_cache(None)
    def multiplicity(a,b,left,right):
        if r==1:
            l=dict(zip(types,left));q=dict(zip(types,right))
            F=binary_paths(a,b,l.get(0,0),l.get(1,0))
            G=binary_paths(b,a,q.get(0,0),q.get(1,0))
            return sum(w*sum(G[:5-t]) for t,w in enumerate(F))
        F=spectrum(a,b,left);G=spectrum(b,a,right)
        return sum(x*y for t,x in F.items() for u,y in G.items() if all(v+w<=4 for v,w in zip(t,u)))
    E={};counts_seen=set();raw_gaps={}
    for i,j in combinations(range(k),2):
        available=[0]*len(types)
        grouped=Counter({((0,)*len(types),0):1})
        for h,mass in enumerate(p):
            if h in (i,j):continue
            u=index[labels[h]];available[u]+=1
            new=Counter()
            for (counts,gap),w in grouped.items():
                key=counts[:u]+(counts[u]+1,)+counts[u+1:]
                new[key,gap+mass]+=w
            grouped.update(new)
        hist=Counter()
        for (left,gap),copies in grouped.items():
            right=tuple(x-y for x,y in zip(available,left))
            hist[gap]+=copies*multiplicity(labels[i],labels[j],left,right)
        counts_seen.add(sum(hist.values()))
        if include_gaps:raw_gaps[i,j]=dict(hist)
        E[i,j]=V.coeff(n,[(t,c) for g,h in hist.items() if h for t,c in
                           ((g+p[i],h),(g+p[j],h),(g,-h),(g+p[i]+p[j],-h))])
    if len(counts_seen)!=1 or min(counts_seen)<=0:raise ValueError('empty or inconsistent order family')
    L=2*counts_seen.pop()
    return (L,E,raw_gaps) if include_gaps else (L,E)
