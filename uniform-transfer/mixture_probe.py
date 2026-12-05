"""Search a distribution of cyclic orders using certified separating formal functions."""
from itertools import permutations,combinations
import json
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
from math import gcd
from fractions import Fraction
import exact_replay as V
import multi_tail as M
import tail
import generate as G

p=(1,2,3,4,5,6,22,44,88)
k=len(p);n=sum(p);s=sum(p[:-1]);base=22
pairs=list(combinations(range(k),2))
core_length=6

def geometry(tight=False):
    orders=np.array([(0,)+q for q in permutations(range(1,k)) if q[0]<q[-1] and (not tight or q[0]==1 or q[-1]==1)],dtype=np.int16)
    groups={}
    # Identify the three variable labels for this search only. Any resulting
    # mixture certificate is verified on the original labeled parts.
    for j,o in enumerate(orders):
        def key(order):
            mapping={};seq=[]
            for x in order:
                x=int(x)
                if x>=core_length:
                    if x not in mapping:mapping[x]=core_length+len(mapping)
                    x=mapping[x]
                seq.append(x)
            return tuple(seq)
        ident=min(key(o),key((0,)+tuple(reversed(o[1:]))))
        groups.setdefault(ident,[]).append(j)
    mapping=np.empty(len(orders),dtype=int)
    glist=list(groups.values())
    for i,group in enumerate(glist):mapping[group]=i
    pos=np.argsort(orders,axis=1)
    sums=np.cumsum(np.array(p,dtype=np.int16)[orders],axis=1)
    ix=np.arange(len(orders))
    basis=[]
    for a,b in pairs:
        u=np.minimum(pos[:,a],pos[:,b]);v=np.maximum(pos[:,a],pos[:,b])
        gap=sums[ix,v-1]-sums[ix,u]
        entries=[]
        for d in (p[a],p[b],p[a]+p[b],0):
            total=gap+d
            entries.append(np.minimum(total,n-total))
        basis.append(entries)
    return orders,mapping,glist,np.asarray(basis)

def constraints(obs,basis,mapping,sizes):
    m=obs['mask'];f=np.array(obs['formal_function'],dtype=np.int64)
    side=sum(a for i,a in enumerate(p) if m>>i&1)
    vals=np.full(basis.shape[-1],-2*f[min(side,n-side)],dtype=np.int64)
    for (i,j),indices in zip(pairs,basis):
        if ((m>>i)^(m>>j))&1:
            a,b,c,d=indices
            vals+=f[a]+f[b]-f[c]-f[d]
    result=np.bincount(mapping,weights=vals)/sizes
    return result/max(1,np.max(np.abs(result)))

def exact_edges(weights,basis):
    E={}
    for ij,ind in zip(pairs,basis):
        v=np.zeros(s+1,dtype=np.int64)
        for coords,sign in zip(ind,(1,1,-1,-1)):
            np.add.at(v,coords,sign*weights)
        E[ij]=v[2:].tolist()
    return 2*int(weights.sum()),E

def check(weights,basis,A,rows):
    L,E=exact_edges(weights,basis);cert={};violations=[];unknown=[]
    for m in range(1,1<<(k-1)):
        v=V.coeff(n,[(sum(x for i,x in enumerate(p) if m>>i&1),-L)])
        for (i,j),row in E.items():
            if ((m>>i)^(m>>j))&1: v=[a+b for a,b in zip(v,row)]
        if not any(v):continue
        sol=G.witness(n,tuple(v))
        if sol is not None:
            cert[str(m)]=sol
            continue
        fit=linprog(np.asarray(v,dtype=float),A_ub=-A.T,b_ub=np.zeros(A.shape[1]),bounds=(-1,1),method='highs')
        if not fit.success:raise ValueError('separator discovery failed')
        x=[Fraction(float(z)).limit_denominator(100000) for z in fit.x]
        from math import lcm
        den=lcm(*(z.denominator for z in x)); f=[0,0]+[int(z*den) for z in x]
        gap=sum(a*b for a,b in zip(f[2:],v))
        if gap>=0 or any(f[a]+f[b]+f[c]+f[a+b+c]<f[a+b]+f[b+c]+f[a+c] for a,b,c in rows):
            unknown.append(m)
            continue
        violations.append(dict(mask=m,formal_function=f,scaled_slack=gap))
    return cert,violations,unknown

def main():
    import gzip
    orders,mapping,groups,basis=geometry();sizes=np.bincount(mapping)
    obj=json.loads(Path('three-free-rounds.json').read_text())
    initial=[item for rd in obj['rounds'] for item in rd['witnesses']]
    state=Path('mixture-separators.json')
    extra=json.loads(state.read_text()) if state.exists() else []
    seen=initial+extra
    rows=M.indices(base,2);tail.triples=lambda _:rows
    G.model=tail.tail_model
    A,_,_=G.model(n)
    constraints_seen=[constraints(obs,basis,mapping,sizes) for obs in seen]
    # Include the unrestricted distribution if optimal. The sparse LP gives
    # a separating-margin solution; round to a positive integer measure.
    for step in range(12):
        mat=np.asarray(constraints_seen)
        allowed=np.ones(len(groups),dtype=bool)
        while allowed.any():
            reduced=mat[:,allowed]
            forcing=(np.max(reduced,axis=1)==0)&(np.min(reduced,axis=1)<0)
            if not forcing.any():break
            allowed &= np.all(mat[forcing]>=0,axis=0)
        if not allowed.any():
            print('candidate symmetry class exhausted',flush=True);return
        reduced=mat[:,allowed]
        active=np.max(np.abs(reduced),axis=1)>0
        reduced=reduced[active]
        # Reserve as much uniform mass as possible. This tends to keep the
        # cyclic weights near the initial base while allowing exact cut repairs.
        avg=np.mean(reduced,axis=1)
        C=-np.column_stack((reduced,avg));eq=np.ones((1,C.shape[1]))
        fit=linprog([0]*(C.shape[1]-1)+[-1],A_ub=C,b_ub=np.zeros(len(reduced)),A_eq=eq,b_eq=[1],bounds=(0,None),method='highs')
        if not fit.success:
            print('master numerical status',fit.message,flush=True);return
        mass=np.zeros(len(groups))
        mass[allowed]=fit.x[:-1]+fit.x[-1]/sum(allowed)
        print('candidate groups',sum(allowed),'constraints',len(mat),'uniform fraction',fit.x[-1],flush=True)
        from math import lcm
        baseline=Fraction(float(fit.x[-1])).limit_denominator(10000000)/int(sum(allowed))
        group_weights=[Fraction(0)]*len(groups)
        for i,x in zip(np.flatnonzero(allowed),fit.x[:-1]):
            group_weights[i]=(baseline+Fraction(float(x)).limit_denominator(10000000))/int(sizes[i])
        common=lcm(*(w.denominator for w in group_weights))
        if common<10**12:
            weights=np.array([int(group_weights[i]*common) for i in mapping],dtype=np.int64)
        else:
            weights=np.rint(mass[mapping]*30000000/sizes[mapping]).astype(np.int64)
        cert,violations,unknown=check(weights,basis,A,rows)
        print('exact separators',len(violations),'unknown',unknown,flush=True)
        if not violations and unknown:return
        if not violations:
            path=Path('three-free-mixture.json.gz')
            data=dict(parts=p,orders=[[orders[i].tolist(),int(w)] for i,w in enumerate(weights) if w],cert=cert)
            path.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
            return
        extra.extend(violations);state.write_text(json.dumps(extra,separators=(',',':')))
        constraints_seen.extend(constraints(obs,basis,mapping,sizes) for obs in violations)
if __name__=='__main__':main()
