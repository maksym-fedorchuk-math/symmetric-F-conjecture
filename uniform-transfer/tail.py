"""A universal last-part certificate. The small parts stay fixed and the tail may vary."""
import argparse
from functools import lru_cache
from itertools import combinations_with_replacement
import gzip
import json
from pathlib import Path
import run
import generate as G
import exact_replay as V
import single_mask

def triples(s):
    return [(a,b,c) for a in range(1,s//3+1) for b in range(a,(s-a)//2+1)
            for c in range(b,s-a-b+1)]

@lru_cache(1)
def tail_model(n):
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.optimize._highspy._core import _Highs, kHighsInf
    s=n//2
    rows=[V.coeff(n,[(a,1),(b,1),(c,1),(a+b+c,1),(a+b,-1),(a+c,-1),(b+c,-1)])
          for a,b,c in triples(s)]
    A=np.array(rows,dtype=np.int64).T.copy()
    matrix=csr_matrix(A,dtype=float)
    model=_Highs()
    for key,value in [('output_flag',False),('threads',1),('solver','simplex'),('presolve','off')]:
        model.setOptionValue(key,value)
    m,p=A.shape
    empty=np.empty(0,np.int32)
    model.addCols(p,np.zeros(p),np.zeros(p),np.full(p,kHighsInf),0,empty,empty,np.empty(0))
    model.addRows(m,np.zeros(m),np.zeros(m),matrix.nnz,matrix.indptr[:-1],matrix.indices,matrix.data)
    return A,[[(i,v) for i,v in enumerate(row) if v] for row in rows],model

def specialize(record, tail):
    p,cert,masks,_=record
    small=tuple(p[:-1])
    n=sum(small)+tail
    index={t:i for i,t in enumerate((a,b,c,n-a-b-c)
        for a in range(1,n//4+1) for b in range(a,(n-a)//3+1)
        for c in range(b,(n-a-b)//2+1))}
    tr=triples(sum(small))
    remap={}
    for mask,(den,terms) in cert.items():
        weights={}
        for i,w in terms:
            a,b,c=tr[i]
            j=index[tuple(sorted((a,b,c,n-a-b-c)))]
            weights[j]=weights.get(j,0)+w
        remap[str(mask)]=[den,list(weights.items())]
    # After folding coordinates, a nonzero formal slack may vanish.
    # A positive sum of nonzero F rows cannot vanish (test an ample class);
    # allow any rows which become zero in the chosen coordinates explicitly.
    rows=V.f_rows(n)
    for mask,(_,terms) in list(remap.items()):
        accum={}
        for j,w in terms:
            for i,v in rows[j]: accum[i]=accum.get(i,0)+w*v
        if not any(accum.values()): del remap[mask]
    return V.verify_case(small+(tail,),remap,masks)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('parts',type=int,nargs='+')
    args=parser.parse_args()
    small=tuple(args.parts)
    s=sum(small)
    original=G.restricted_gaps
    G.restricted_gaps=lambda p,r: single_mask.gaps(p,r[0]) if len(r)==1 else original(p,r)
    G.model=tail_model
    record=G.discover(small+(s+1,))
    for b in (1,max(small)+1,s+1,2*s+3):
        print('specialization',b,specialize(record,b),flush=True)
    path=Path('tail-'+'-'.join(map(str,small))+'.json.gz')
    path.write_bytes(gzip.compress(json.dumps(record,separators=(',',':')).encode(),mtime=0))
