"""Average all cyclic orders with the first two labels adjacent; certify the pair-tight slice."""
from fractions import Fraction
from itertools import combinations
from math import comb,lcm
import gzip
import json
from pathlib import Path
import exact_replay as V

def edges(p):
    k=len(p); n=sum(p); others=tuple(range(2,k))
    coarse=tuple(p[2:])+(p[0]+p[1],)
    L,old=V.cycle_edges(coarse,())
    # Common multiplier 2 for the two orientations of the adjacent pair.
    scale=2*L
    out={(i+2,j+2):[2*x for x in v] for (i,j),v in old.items() if j<k-2}
    out[0,1]=V.coeff(n,[(p[0],scale//2),(p[1],scale//2),(p[0]+p[1],-scale//2)])
    for j in others:
        rest=[i for i in others if i!=j]
        for a in (0,1):
            terms=[]
            for size in range(len(rest)+1):
                weight=scale//(4*(k-2)*comb(k-3,size))
                assert weight*4*(k-2)*comb(k-3,size)==scale
                for U in combinations(rest,size):
                    start=sum(p[t] for t in U)
                    for s in (start,start+p[1-a]):
                        terms.extend([(s+p[j],weight),(s+p[a],weight),(s+p[j]+p[a],-weight),(s,-weight)])
            out[a,j]=V.coeff(n,terms)
    return scale,out

def slacks(p):
    n=sum(p);k=len(p);L,E=edges(p)
    for m in range(1,1<<(k-1)):
        v=V.coeff(n,[(sum(x for i,x in enumerate(p) if m>>i&1),-L)])
        for (i,j),row in E.items():
            if ((m>>i)^(m>>j))&1:v=[a+b for a,b in zip(v,row)]
        if m.bit_count() in (1,k-1) or m==3:
            if any(v):raise ValueError(('required equality',m))
        yield m,v

def discover(p):
    import generate as G
    import numpy as np
    from scipy.optimize import linprog
    proofs={};bad=[]
    for m,v in slacks(p):
        if not any(v):continue
        cert=G.witness(sum(p),tuple(v))
        if cert is None:
            A,_,_=G.model(sum(p))
            fit=linprog(v,A_ub=-A.T,b_ub=np.zeros(A.shape[1]),bounds=(-1,1),method='highs')
            if fit.success:
                xs=[Fraction(float(x)).limit_denominator(100000) for x in fit.x]
                den=lcm(*(q.denominator for q in xs)); f=[int(q*den) for q in xs]
                if all(sum(f[j]*w for j,w in row)>=0 for row in V.f_rows(sum(p))) and sum(a*b for a,b in zip(f,v))<0:
                    bad.append([m,f]);break
            raise ValueError(('unresolved discovery',m))
        proofs[str(m)]=cert
    return [p,proofs,bad]

def replay(obj):
    p,proof,bad=obj
    rows=V.f_rows(sum(p))
    if bad:
        m,f=bad[0]
        assert all(sum(f[j]*w for j,w in row)>=0 for row in rows)
        v=dict(slacks(p))[m]
        gap=sum(a*b for a,b in zip(f,v));assert gap<0
        print('fixed adjacent-cycle template fails on mask',m,'scaled gap',gap)
    else:
        old=V.cycle_edges
        try:
            L,E=edges(p);V.cycle_edges=lambda p,r:(L,E)
            print('whole-cone pair-tight certificate:',V.verify_case(tuple(p),proof,[]))
        finally:V.cycle_edges=old

if __name__=='__main__':
    p=(1,2,3,4,5,6,7,8,9,10,16)
    obj=discover(p);replay(obj)
    Path('pair-template-71.json.gz').write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode(),mtime=0))
