"""Resumable mixture discovery for fixed core with arbitrarily many free labels."""
import argparse
import gzip
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
import mixture_probe as M
import formal_rows
import generate as G
import tail

def run(core,free,iterations,tight=False,seed=None):
    r=free-1;base=sum(core)+1;basis_weights=[base<<i for i in range(r)]
    p=core+tuple(basis_weights)+(base<<r,);k=len(p)
    M.p=p;M.k=k;M.n=sum(p);M.s=sum(p[:-1]);M.base=base;M.core_length=len(core);M.pairs=list(combinations(range(k),2))
    stem=('tight-mixture-' if tight else 'mixture-')+str(free)+'free-'+'-'.join(map(str,core))
    state=Path(stem+'-separators.json');certificate=Path(stem+'.json.gz')
    if certificate.exists():return
    obs=json.loads(state.read_text()) if state.exists() else []
    orders,mapping,groups,basis=M.geometry(tight);sizes=np.bincount(mapping)
    rows=formal_rows.indices(core,(1,)*r);tail.triples=lambda _:rows
    G.model=tail.tail_model
    A,_,_=G.model(sum(p))
    mats=[M.constraints(x,basis,mapping,sizes) for x in obs]
    print('formal dimension',M.s-1,'rows',len(rows),'cycle groups',len(groups),flush=True)
    for step in range(iterations):
        if not mats:
            if seed is None:
                weights=np.ones(len(orders),dtype=np.int64)
            else:
                with gzip.open(seed,'rt') as stream:
                    prior=json.load(stream)
                source={tuple(o):w for o,w in prior['orders']}
                weights=np.array([source.get(tuple(o),0) for o in orders],dtype=np.int64)
                if not weights.any():raise ValueError('seed has no matching cyclic orders')
        else:
            mat=np.asarray(mats);allowed=np.ones(len(groups),dtype=bool)
            while allowed.any():
                reduced=mat[:,allowed]
                forcing=(np.max(reduced,axis=1)==0)&(np.min(reduced,axis=1)<0)
                if not forcing.any():break
                allowed &= np.all(mat[forcing]>=0,axis=0)
            if not allowed.any():
                print('No candidate group after exact-zero filtering; exact obstruction requires independent replay.');return
            reduced=mat[:,allowed]
            reduced=reduced[np.max(np.abs(reduced),axis=1)>0]
            C=-np.column_stack((reduced,np.mean(reduced,axis=1)))
            eq=np.ones((1,C.shape[1]))
            fit=linprog([0]*(C.shape[1]-1)+[-1],A_ub=C,b_ub=np.zeros(len(reduced)),A_eq=eq,b_eq=[1],bounds=(0,None),method='highs')
            if not fit.success:print('unresolved master:',fit.message);return
            baseline=Fraction(float(fit.x[-1])).limit_denominator(1000000)/int(sum(allowed))
            mass=[Fraction(0)]*len(groups)
            for i,x in zip(np.flatnonzero(allowed),fit.x[:-1]):
                mass[i]=(baseline+Fraction(float(x)).limit_denominator(1000000))/int(sizes[i])
            denom=lcm(*(x.denominator for x in mass))
            if denom<10**11:weights=np.array([int(mass[i]*denom) for i in mapping],dtype=np.int64)
            else:weights=np.array([round(float(mass[i])*1e8) for i in mapping],dtype=np.int64)
            print('step',step,'constraints',len(mats),'surviving groups',sum(allowed),'uniform fraction',fit.x[-1],flush=True)
        cert,neg,unknown=M.check(weights,basis,A,rows)
        print('exact separators',len(neg),'unknown',unknown,flush=True)
        if not neg and not unknown:
            data=dict(parts=p,orders=[[orders[i].tolist(),int(w)] for i,w in enumerate(weights) if w],cert=cert)
            certificate.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
            print('saved',certificate,flush=True);return
        if not neg:return
        obs.extend(neg);state.write_text(json.dumps(obs,separators=(',',':')))
        mats.extend(M.constraints(x,basis,mapping,sizes) for x in neg)
if __name__=='__main__':
    cli=argparse.ArgumentParser();cli.add_argument('free',type=int);cli.add_argument('core',type=int,nargs='+')
    cli.add_argument('--iterations',type=int,default=12)
    cli.add_argument('--tight',action='store_true')
    cli.add_argument('--seed',type=Path)
    a=cli.parse_args();run(tuple(a.core),a.free,a.iterations,a.tight,a.seed)
