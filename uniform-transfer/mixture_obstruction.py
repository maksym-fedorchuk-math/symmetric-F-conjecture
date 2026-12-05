"""Certify the failure of a single adjacent-cycle measure on the three-free formal cone."""
import json
from math import lcm
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import mixture_probe as M

def raw(obs,basis):
    f=np.asarray(obs['formal_function'],dtype=np.int64);cut=obs['mask']
    mass=sum(a for i,a in enumerate(M.p) if cut>>i&1)
    out=np.full(basis.shape[-1],-2*f[min(mass,M.n-mass)],dtype=np.int64)
    for (i,j),(a,b,c,d) in zip(M.pairs,basis):
        if ((cut>>i)^(cut>>j))&1:out+=f[a]+f[b]-f[c]-f[d]
    return out

def solve(R,obs,kind):
    norms=np.max(np.abs(R),axis=1);norms[norms==0]=1
    B=R/norms[:,None]
    m,g=B.shape
    C=np.column_stack((B.T,np.ones(g)));eq=np.ones((1,m+1));eq[0,-1]=0
    fit=linprog([0]*m+[-1],A_ub=C,b_ub=np.zeros(g),A_eq=eq,b_eq=[1],bounds=[(0,None)]*m+[(None,None)],method='highs')
    if not fit.success:return False
    print(kind,'numerical separation margin',fit.x[-1],flush=True)
    if fit.x[-1]<1.e-10:return False
    for factor in (10**7,10**10,10**13):
        terms=[]
        for i,x in enumerate(fit.x[:-1]):
            if x>0 and (w:=round(float(x)*factor)):
                terms.append((i,Fraction(w,int(norms[i]))))
        D=lcm(*(q.denominator for _,q in terms))
        upper=max(sum(int(R[i,j])*int(q*D) for i,q in terms) for j in range(g))
        if upper<0:
            data={'type':kind,'parts':M.p,'upper_integer':upper,'terms':[{'mask':obs[i]['mask'],'f':obs[i]['formal_function'],'weight':int(q*D)} for i,q in terms]}
            Path('tight-three-exact-obstruction.json').write_text(json.dumps(data,separators=(',',':')))
            print('exact obstruction',kind,'terms',len(terms),'worst column',upper,flush=True);return True
    return False

if __name__=='__main__':
    obs=json.loads(Path('tight-mixture-3free-1-2-3-4-5-6-separators.json').read_text())
    o,mapping,groups,basis=M.geometry(True)
    R=np.array([raw(x,basis) for x in obs])
    if not solve(R,obs,'all-adjacent-orders'):
        agg=np.stack([np.sum(R[:,idx],axis=1) for idx in groups],axis=1)
        print('group sizes',sorted(set(map(len,groups))),flush=True)
        solve(agg,obs,'symmetrized-adjacent-orders')
