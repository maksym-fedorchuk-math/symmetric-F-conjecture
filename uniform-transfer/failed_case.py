"""On discovery failure retain independently checked evidence without certifying the partition."""
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
import json
import os
import tempfile
import exact_replay as V
import explicit_replay as E
import compressed_replay as C

def diagnose(p,reason,dest):
    import numpy as np
    from scipy.optimize import linprog
    import generate as G
    import pointwise
    n=sum(p);k=len(p);pairs=list(combinations(range(k),2))
    A,_,_=G.model(n);rows=E.rows(n)
    L,graph=V.cycle_edges(tuple(p),())
    obj={'partition':p,'discovery_error':str(reason),'weighting_tested':'unrestricted uniform cyclic order','status':'no exact separator recovered'}
    for mask in range(1,1<<(k-1)):
        if min(mask.bit_count(),k-mask.bit_count())<3:continue
        v=V.coeff(n,[(sum(a for i,a in enumerate(p) if mask>>i&1),-L)])
        for (i,j),edge in graph.items():
            if ((mask>>i)^(mask>>j))&1:v=[a+b for a,b in zip(v,edge)]
        fit=linprog(v,A_ub=-A.T,b_ub=np.zeros(A.shape[1]),bounds=(-1,1),method='highs')
        if not fit.success or fit.fun>=-1e-8:continue
        f=[Fraction(float(x)).limit_denominator(10**6) for x in fit.x]
        den=lcm(*(x.denominator for x in f));ints=[int(x*den) for x in f]
        value=sum(a*b for a,b in zip(ints,v))
        if value>=0 or not all(sum(ints[j]*w for j,w in row)>=0 for row in rows):continue
        folded=[0,0]+ints;actual=[folded[min(t,n-t)] for t in range(n+1)]
        obj.update(status='exact negative cut for the tested weighting',mask=mask,scale=L,scaled_slack=value,ambient_function=actual)
        for label,tight in [('unrestricted_graph',False),('first_pair_tight_graph',True)]:
            matrix,rhs=pointwise.matrices(p,folded,tight)
            obj[label]=pointwise.classify(matrix,rhs)
        break
    path=dest/('discovery-obstruction-'+'-'.join(map(str,p))+'.json')
    with tempfile.NamedTemporaryFile(mode='w',delete=False,dir=dest) as out:
        json.dump(obj,out,separators=(',',':'));tmp=out.name
    os.replace(tmp,path)
    return path
