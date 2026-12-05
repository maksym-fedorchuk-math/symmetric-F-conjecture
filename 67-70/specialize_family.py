"""Specialize a formal proof to a conventional ambient explicit-graph certificate."""
from collections import Counter
from functools import lru_cache
import gzip
from itertools import combinations
from pathlib import Path
import exact_replay as V
import formal_rows

ROOT=Path(__file__).resolve().parent

@lru_cache(None)
def catalogue():
    result=[]
    for path in sorted(ROOT.glob('tail-*.json.gz')):
        core=tuple(map(int,path.name.removesuffix('.json.gz').split('-')[1:]))
        result.append((core,1,path,'tail'))
    for path in sorted(ROOT.glob('multi-*.json.gz')):
        fields=path.name.removesuffix('.json.gz').split('-')
        result.append((tuple(map(int,fields[2:])),int(fields[1])+1,path,'multi'))
    for path in sorted(ROOT.glob('mixture-*free-*.json.gz')):
        fields=path.name.removesuffix('.json.gz').split('-')
        result.append((tuple(map(int,fields[2:])),int(fields[1].removesuffix('free')),path,'mixture'))
    path=ROOT/'three-free-mixture.json.gz'
    if path.exists():result.append(((1,2,3,4,5,6),3,path,'mixture'))
    return sorted(result,key=lambda item:(-item[1],item[0]))

@lru_cache(24)
def load(core,free,path,kind):
    with gzip.open(path,'rb') as f:obj=V.read_record(f.read())
    if kind=='mixture':
        p=tuple(obj['parts']);proof=obj['cert'];k=len(p);n=sum(p)
        bins={ij:Counter() for ij in combinations(range(k),2)};count=0
        for order,weight in obj['orders']:
            count+=weight
            for i in range(k):
                gap=0
                for j in range(i+1,k):
                    u,v=sorted((order[i],order[j]));bins[u,v][gap]+=weight;gap+=p[order[j]]
        L=2*count
        E={ij:V.coeff(n,[(t,c) for g,h in v.items() for t,c in
                    ((g+p[ij[0]],h),(g+p[ij[1]],h),(g,-h),(g+p[ij[0]]+p[ij[1]],-h))]) for ij,v in bins.items()}
    else:
        p,proof,masks,bad=obj if kind=='tail' else obj['record']
        if bad is not None:raise ValueError('unresolved family')
        p=tuple(p);L,E=V.cycle_edges(p,masks)
    n=sum(p);s=n//2
    # Restore the formal X1 column. On the standard quadratic each edge
    # weight is p_i*p_j independently of the order and its measure.
    full={}
    for (i,j),row in E.items():
        residual=L*p[i]*p[j]-sum(c*t*(n-t) for t,c in enumerate(row,2))
        if residual%(n-1):raise ValueError('nonintegral X1 coefficient')
        full[i,j]=[0,residual//(n-1)]+row
    return L,full,proof,formal_rows.indices(core,(1,)*(free-1))

@lru_cache(4)
def row_index(n):
    return {q:i for i,q in enumerate((a,b,c,n-a-b-c) for a in range(1,n//4+1)
               for b in range(a,(n-a)//3+1) for c in range(b,(n-a-b)//2+1))}

def witness(p):
    n=sum(p);k=len(p);dim=n//2-1
    for core,free,path,kind in catalogue():
        if len(core)+free!=k:continue
        for d in (x//core[0] for x in p if x%core[0]==0):
            fixed=tuple(d*x for x in core)
            if not all(v in p for v in fixed):continue
            variables=tuple(x for x in p if x not in fixed)
            if len(variables)!=free:continue
            order=tuple(p.index(x) for x in fixed+variables)
            L,E,proof,triples=load(core,free,path,kind)
            s=len(next(iter(E.values())))-1
            trans=[formal_rows.translated(t,core,(1,)*(free-1),variables,d) for t in range(s+1)]
            cols=[min(x,n-x)-2 for x in trans]
            target={}
            for (i,j),row in E.items():
                v=[0]*dim
                for c,z in zip(cols,row):
                    if c>=0:v[c]+=z
                target[tuple(sorted((order[i],order[j])))]=v
            lookup=row_index(n);local_to_global=[]
            for a,b,c in triples:
                x,y,z=trans[a],trans[b],trans[c]
                local_to_global.append(lookup[tuple(sorted((x,y,z,n-x-y-z)))])
            cert={}
            for key,(den,terms) in proof.items():
                mask=int(key)
                actual=sum(1<<order[i] for i in range(k) if mask>>i&1)
                if actual>>(k-1):actual^=(1<<k)-1
                coeff=Counter()
                for j,w in terms:coeff[local_to_global[j]]+=w
                cert[str(actual)]=[den,sorted(coeff.items())]
            record=[list(p),L,[target[e] for e in combinations(range(k),2)],cert]
            return {'format':'explicit-graph-v1','source_family':path.name,'proof':record}
    return None
