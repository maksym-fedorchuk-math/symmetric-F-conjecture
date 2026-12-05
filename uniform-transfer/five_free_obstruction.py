"""Extract a short exact elimination of every cyclic measure in the five-free formal test."""
import json
from itertools import combinations
from pathlib import Path
import numpy as np
import mixture_probe as M
import mixture_obstruction as O

core=(1,2,3,4)
p=(1,2,3,4,11,22,44,88,176)
def find():
    M.p=p;M.k=len(p);M.n=sum(p);M.s=sum(p[:-1]);M.core_length=4
    M.pairs=list(combinations(range(len(p)),2))
    orders,mapping,groups,basis=M.geometry(False)
    obs=json.loads(Path('mixture-5free-1-2-3-4-separators.json').read_text())
    # These bounds keep every sum used in the search within int64.
    assert max(abs(v) for x in obs for v in x['formal_function'])*4*36*120<2**63
    R=np.asarray([O.raw(x,basis) for x in obs])
    group_sums=np.stack([R[:,idx].sum(axis=1) for idx in groups],axis=1)
    remaining=np.ones(len(groups),dtype=bool);records=[]
    while remaining.any():
        cols=group_sums[:,remaining]
        candidates=np.flatnonzero((cols.max(axis=1)<=0)&(cols.min(axis=1)<0))
        if not len(candidates):raise ValueError('exact elimination stalled')
        i=max(candidates,key=lambda j:int((cols[j]<0).sum()))
        remaining &= group_sums[i]>=0
        records.append(dict(mask=obs[i]['mask'],f=obs[i]['formal_function'],groups_remaining=int(remaining.sum())))
    Path('five-free-exact-obstruction.json').write_text(json.dumps(dict(parts=p,steps=records),separators=(',',':')))
    print('orders',len(orders),'group sizes',set(map(len,groups)),'remaining by step',[x['groups_remaining'] for x in records])
if __name__=='__main__':find()
