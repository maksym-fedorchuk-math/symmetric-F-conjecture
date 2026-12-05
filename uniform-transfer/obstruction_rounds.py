"""Trace the greedy mask rule using only exact accepted separating functions."""
from fractions import Fraction
from itertools import permutations
import json
from math import lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
import exact_replay as V
import multi_tail as M
import tail

def run():
    p=(1,2,3,4,5,6,22,44,88);base=22;s=87;n=sum(p);k=len(p)
    local=M.indices(base,2);tail.triples=lambda s:local;tail.tail_model.cache_clear()
    A,_,_=tail.tail_model(n);costs=np.zeros(A.shape[1])
    cycles=[(0,)+q for q in permutations(range(1,k))]
    masks=[];rounds=[]
    for step in range(6):
        scale,edges=V.cycle_edges(p,tuple(masks)); negatives=[]
        for m in range(1,1<<(k-1)):
            if m in masks or min(m.bit_count(),k-m.bit_count())<3:continue
            v=V.coeff(n,[(sum(x for i,x in enumerate(p) if m>>i&1),-scale)])
            for (i,j),e in edges.items():
                if ((m>>i)^(m>>j))&1:v=[a+b for a,b in zip(v,e)]
            fit=linprog(v,A_ub=-A.T,b_ub=costs,bounds=(-1,1),method='highs')
            if not fit.success or fit.fun>=-1e-8: continue
            xs=[Fraction(float(x)).limit_denominator(100000) for x in fit.x]
            d=lcm(*(x.denominator for x in xs));f=[0,0]+[int(d*x) for x in xs]
            if any(f[a]+f[b]+f[c]+f[a+b+c]<f[a+b]+f[b+c]+f[a+c] for a,b,c in local):continue
            gap=sum(a*b for a,b in zip(v,f[2:]))
            if gap<0: negatives.append(dict(mask=m,formal_function=f,scaled_slack=gap))
        prev=list(masks)
        for obs in negatives:
            m=obs['mask'];masks.append(m)
            cycles=[o for o in cycles if sum(((m>>o[i])^(m>>o[i-1]))&1 for i in range(k))<=4]
        rounds.append(dict(prior_masks=prev,scale=scale,witnesses=negatives,remaining_cycles=len(cycles)))
        Path('three-free-rounds.json').write_text(json.dumps(dict(parts=p,rounds=rounds),separators=(',',':')))
        print(step,len(negatives),len(cycles),flush=True)
        if not negatives or not cycles:break
if __name__=='__main__':run()
