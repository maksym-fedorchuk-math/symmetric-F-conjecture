"""Exact joint coarse/shift feasibility for a fixed rational function."""
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
import json
import exact_replay as V

def system(p):
    k=len(p)
    pairs=list(combinations(range(k),2))
    rows=[[int(((m>>i)^(m>>j))&1) for i,j in pairs] for m in range(1,1<<(k-1))]
    sums=[sum(a for i,a in enumerate(p) if m>>i&1) for m in range(1,1<<(k-1))]
    equal=[i for i in range(len(rows)) if (i+1).bit_count() in (1,k-1) or i+1==3]
    return pairs,rows,sums,equal

def check(data):
    p=data['parts'];n=sum(p); f=data['f'];den=data['denominator'];weights=data['edge_numerators']
    assert len(f)==n+1 and f[0]==0 and all(f[i]==f[n-i] for i in range(n+1))
    # Full ambient F rows, without normalizing f(1).
    for a in range(1,n//4+1):
        for b in range(a,(n-a)//3+1):
            for c in range(b,(n-a-b)//2+1):
                d=n-a-b-c
                assert f[a]+f[b]+f[c]+f[d]>=f[a+b]+f[a+c]+f[a+d]
    pairs,rows,sums,equal=system(p)
    assert den>0 and len(weights)==len(pairs)
    for i,(row,mass) in enumerate(zip(rows,sums)):
        slack=sum(a*b for a,b in zip(row,weights))-den*f[mass]
        assert slack>=0 and (i not in equal or slack==0)
    print(len(rows)-len(p),'proper cuts;',len(p),'singletons; pair equality verified')

def solve():
    import numpy as np
    from scipy.optimize import linprog
    p=[1,2,3,4,5,6,7,8,9,10,16]; n=sum(p)
    f=[(2*t%n)*(n-(2*t%n)) for t in range(n+1)]
    pairs,rows,sums,equal=system(p)
    A=np.array(rows); b=np.array([f[t] for t in sums])
    result=linprog(np.zeros(len(pairs)),A_ub=-A,b_ub=-b,A_eq=A[equal],b_eq=b[equal],bounds=(None,None),method='highs')
    if not result.success:raise ValueError(result.message)
    w=[Fraction(float(a)).limit_denominator(100000) for a in result.x]
    den=lcm(*(a.denominator for a in w))
    data={'parts':p,'f':f,'denominator':den,'edge_numerators':[int(a*den) for a in w]}
    check(data)
    Path('pair-slice-71-fixture.json').write_text(json.dumps(data,separators=(',',':')))

if __name__=='__main__':solve()
