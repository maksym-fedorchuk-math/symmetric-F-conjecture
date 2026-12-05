"""Independent formal row construction by distributing each kind of unit among three boxes."""
from itertools import product
from math import prod

def indices(core,caps):
    bounds=(sum(core),)+tuple(caps)
    steps=[prod(u+1 for u in bounds[:j]) for j in range(len(bounds))]
    triples=[[(a,b,c) for a in range(mx+1) for b in range(mx-a+1) for c in range(mx-a-b+1)] for mx in bounds]
    out=[]
    for vector in product(*triples):
        a,b,c=(sum(row[t]*step for row,step in zip(vector,steps)) for t in range(3))
        if 0<a<=b<=c:out.append((a,b,c))
    return sorted(out)

def translated(t,core,caps,values,d):
    bounds=(sum(core),)+tuple(caps)
    weights=(d,)+tuple(values[:-1])
    ans=0
    for cap,w in zip(bounds,weights):
        t,unit=divmod(t,cap+1);ans+=unit*w
    assert t==0
    return ans
