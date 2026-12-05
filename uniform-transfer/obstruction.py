"""Expose an exact obstruction to the restricted-cycle rule on a formal core."""
from fractions import Fraction
import gzip
from itertools import permutations
import json
from math import lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
import generate as G
import multi_tail as M
import tail
import exact_replay as V

def produce():
    core=(1,2,3,4,5,6)
    markers=2
    base=sum(core)+1
    p=core+(base,2*base,4*base)
    n=sum(p)
    rows=M.indices(base,markers)
    tail.triples=lambda s: rows
    tail.tail_model.cache_clear()
    A,_,_=tail.tail_model(n)
    scale,edges=V.cycle_edges(p,[])
    k=len(p)
    subset=[]
    example=None
    # Add a mask only after exact proof a formal F-nef function violates
    # its unrestricted cyclic slack. Stop once no simultaneously allowed cycle exists.
    cycles=list(permutations(range(1,k)))
    for mask in range(1,1<<(k-1)):
        if mask.bit_count()<3 or k-mask.bit_count()<3: continue
        v=V.coeff(n,[(sum(x for i,x in enumerate(p) if mask>>i&1),-scale)])
        for (i,j),e in edges.items():
            if ((mask>>i)^(mask>>j))&1: v=[a+b for a,b in zip(v,e)]
        result=linprog(v,A_ub=-A.T,b_ub=np.zeros(A.shape[1]),bounds=(-1,1),method='highs')
        if not result.success or result.fun>=-1e-7: continue
        xs=[Fraction(float(z)).limit_denominator(100000) for z in result.x]
        den=lcm(*(q.denominator for q in xs)); vals=[int(q*den) for q in xs]
        # Convert to Python integers throughout.
        fv=[0,0]+vals
        if min(fv[a]+fv[b]+fv[c]+fv[a+b+c]-fv[a+b]-fv[b+c]-fv[a+c] for a,b,c in rows)<0: continue
        gap=sum(a*b for a,b in zip(v,vals))
        if gap>=0: continue
        subset.append({'mask':mask,'formal_function':fv,'scaled_slack':gap})
        def allowed(perm):
            order=(0,)+perm
            return sum(((mask>>order[i])^(mask>>order[i-1]))&1 for i in range(k))<=4
        cycles=[c for c in cycles if allowed(c)]
        if subset:
            obj=dict(core=core,markers=markers,representative=p,scale=scale,
                     obstruction=subset,surviving_oriented_cycles=len(cycles))
            Path('three-free-obstruction.json').write_text(json.dumps(obj,separators=(',',':')))
        if not cycles: break
    print('masks',len(subset),'surviving cycles',len(cycles),flush=True)

if __name__=='__main__': produce()
