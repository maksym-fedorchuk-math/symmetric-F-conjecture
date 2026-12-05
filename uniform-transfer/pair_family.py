"""Certify the exact pair-tight lift uniformly as the final part and common scale vary."""
import gzip
import json
from math import comb,factorial,lcm
from pathlib import Path
import adjacent_pair as A
import exact_replay as V
import replay_pair as P
import replay_tail
import sys

def find(core,path):
    import generate as G
    import tail
    p=tuple(core)+(sum(core)+1,)
    G.model=tail.tail_model
    G.witness.cache_clear()
    proof={}
    for m,v in A.slacks(p):
        if any(v):
            witness=G.witness(sum(p),tuple(v))
            if witness is None:raise ValueError(('unresolved local cone',m))
            proof[str(m)]=witness
    path.write_bytes(gzip.compress(json.dumps([p,proof,[],None],separators=(',',':')).encode(),mtime=0))

def replay(path):
    with gzip.open(path,'rt') as stream:p,proof,_,_=json.load(stream)
    if '3' in proof:raise ValueError('pair cut is not tight')
    k=len(p)
    L,E=P.exact_edges(p)
    source_scale=4*(k-2)*lcm(*(comb(k-3,i) for i in range(k-2)))
    factor=L//source_scale
    assert L==factor*source_scale
    # Put exact independent edge vectors on the original discovery scale.
    assert all(x%factor==0 for e in E.values() for x in e)
    lower={ij:[v//factor for v in e] for ij,e in E.items()}
    old=V.cycle_edges
    try:
        V.cycle_edges=lambda p,r:(source_scale,lower)
        return replay_tail.replay(path)
    finally:V.cycle_edges=old

if __name__=='__main__':
    core=tuple(map(int,sys.argv[1:]))
    dest=Path('pair-family-'+'-'.join(map(str,core))+'.json.gz')
    if not dest.exists():find(core,dest)
    print(dest,replay(dest),flush=True)
