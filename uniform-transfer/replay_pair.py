"""Independent adjacency-conditioned cycle count and integer replay."""
from itertools import combinations
from math import factorial
import gzip
import sys
import exact_replay as V

def exact_edges(p):
    k=len(p);n=sum(p);P={0,1}
    E={}
    for i,j in combinations(range(k),2):
        others=set(range(k))-{i,j}; ends=P&{i,j}
        entries=[]; count=0
        for l in range(k-1):
            for group in combinations(sorted(others),l):
                U=set(group);T=others-U;u=len(U);t=len(T)
                H=factorial(u)*factorial(t)
                if len(ends)==2: H*=int(not U or not T)
                elif len(ends)==1: H//=u if (P-ends)<=U else t
                elif P<=U: H=2*factorial(u-1)*factorial(t)
                elif P<=T: H=2*factorial(t-1)*factorial(u)
                else:H=0
                s=sum(p[x] for x in U);count+=H
                entries.extend(((s+p[i],H),(s+p[j],H),(s,-H),(s+p[i]+p[j],-H)))
        assert count==2*factorial(k-2)
        E[i,j]=V.coeff(n,entries)
    return 4*factorial(k-2),E

def replay(path):
    with gzip.open(path,'rb') as source:p,proof,bad=V.read_record(source.read())
    assert not bad
    L,E=exact_edges(p)
    from math import comb,lcm
    source_scale=4*(len(p)-2)*lcm(*(comb(len(p)-3,i) for i in range(len(p)-2)))
    assert L%source_scale==0
    factor=L//source_scale
    cert={mask:[den,[[i,w*factor] for i,w in xs]] for mask,(den,xs) in proof.items()}
    old=V.cycle_edges
    try:
        V.cycle_edges=lambda p,r:(L,E)
        assert '3' not in cert
        return V.verify_case(tuple(p),cert,[])
    finally:V.cycle_edges=old

if __name__=='__main__':
    for path in sys.argv[1:]:print(path,replay(path),flush=True)
