"""Exact pointwise graph/slice witnesses; independent of a fixed cyclic measure."""
import gzip
import json
from fractions import Fraction
from math import lcm
from pathlib import Path
import formal_rows
import pair_slice

def encode(values):
    q=[Fraction(float(x)).limit_denominator(10**6) for x in values]
    d=lcm(*(v.denominator for v in q));return d,[int(v*d) for v in q]

def check_one(A,b,proof):
    if proof['type']=='graph':
        d=proof['den'];w=proof['w']
        return d>0 and all(sum(x*y for x,y in zip(row,w))>=d*rhs for row,rhs in zip(A,b))
    y=proof['y']
    return min(y)>=0 and sum(v*w for v,w in zip(y,b))>0 and all(sum(row[j]*v for row,v in zip(A,y))==0 for j in range(len(A[0])))

def classify(A,b):
    import numpy as np
    from scipy.optimize import linprog
    M=np.asarray(A,dtype=float);rhs=np.asarray(b,dtype=float)
    fit=linprog(np.zeros(M.shape[1]),A_ub=-M,b_ub=-rhs,bounds=(None,None),method='highs')
    if fit.success:
        den,w=encode(fit.x);proof={'type':'graph','den':den,'w':w}
    else:
        eq=np.vstack((M.T,np.ones(M.shape[0])));target=np.zeros(eq.shape[0]);target[-1]=1
        dual=linprog(-rhs,A_eq=eq,b_eq=target,bounds=(0,None),method='highs')
        if not dual.success:return None
        _,y=encode(dual.x);proof={'type':'infeasible','y':y}
    return proof if check_one(A,b,proof) else None

def matrices(p,f,tight):
    pairs,rows,sizes,equal=pair_slice.system(p)
    n=sum(p);single=[i for i in equal if (i+1)!=3]
    extra=single+([2] if tight else [])
    A=rows+[[-v for v in rows[i]] for i in extra]
    b=[f[min(t,n-t)] for t in sizes]
    return A,b+[-b[i] for i in extra]

def run(root,core,free,source):
    base=sum(core)+1;r=free-1
    p=tuple(core)+tuple(base<<j for j in range(free))
    local=formal_rows.indices(core,(1,)*r)
    obs=json.loads(source.read_text())
    seen=set();found=[];unknown=0
    for obs_i,item in enumerate(obs):
        f=tuple(item['formal_function'])
        if f in seen:continue
        seen.add(f)
        assert all(f[a]+f[b]+f[c]+f[a+b+c]>=f[a+b]+f[a+c]+f[b+c] for a,b,c in local)
        A,b=matrices(p,f,True);proof=classify(A,b)
        if not proof:unknown+=1;continue
        obj={'f':f,'tight':proof,'source_index':obs_i}
        if proof['type']=='infeasible':
            A,b=matrices(p,f,False);obj['unrestricted']=classify(A,b)
            print('tight infeasible, unrestricted',obj['unrestricted']['type'] if obj['unrestricted'] else 'unknown',obs_i,flush=True)
        found.append(obj)
    out=root/('pointwise-'+str(free)+'free.json.gz')
    out.write_bytes(gzip.compress(json.dumps({'core':core,'parts':p,'cases':found,'unknown':unknown},separators=(',',':')).encode(),mtime=0))
    print(free,len(seen),'distinct functions',len(found),'exact cases',unknown,'unknown',flush=True)
if __name__=='__main__':
    root=Path(__file__).resolve().parent
    run(root,(1,2,3,4,5,6),3,root/'tight-mixture-3free-1-2-3-4-5-6-separators.json')
    run(root,(1,2,3,4),5,root/'mixture-5free-1-2-3-4-separators.json')
