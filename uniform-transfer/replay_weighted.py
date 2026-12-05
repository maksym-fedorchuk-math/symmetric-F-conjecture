"""Independent integer replay of a cyclic measure on a mixed-radix family."""
from collections import Counter
import gzip
from itertools import combinations
from math import prod
from pathlib import Path
import argparse
import exact_replay as V
import formal_rows

def replay(path,core,caps,values=None,d=1):
    with gzip.open(path,'rb') as stream:obj=V.read_record(stream.read())
    radix=(sum(core)+1,)+tuple(c+1 for c in caps);s=prod(radix)-1
    markers=tuple(prod(radix[:j+1]) for j in range(len(caps)))
    rep=tuple(core)+tuple(c*w for c,w in zip(caps,markers))+(s+1,)
    if values is None:values=markers+(s+1,)
    assert d>0 and len(values)==len(caps)+1 and min(values)>0
    parts=tuple(d*x for x in core)+tuple(c*w for c,w in zip(caps,values))+(values[-1],)
    n=sum(parts)
    ts=lambda i:formal_rows.translated(i,core,caps,values,d)
    rows=[]
    for a,b,c in formal_rows.indices(core,caps):
        x,y,z=ts(a),ts(b),ts(c)
        assert n-x-y-z>=1
        coeff=V.coeff(n,[(x,1),(y,1),(z,1),(n-x-y-z,1),(x+y,-1),(y+z,-1),(x+z,-1)])
        rows.append(tuple((j,w) for j,w in enumerate(coeff) if w))
    if 'orders' in obj:
        assert tuple(obj['parts'])==rep
        k=len(parts); hist={ij:Counter() for ij in combinations(range(k),2)};count=0;seen=set()
        for order,weight in obj['orders']:
            assert sorted(order)==list(range(k)) and order[0]==0 and tuple(order) not in seen
            assert type(weight) is int and weight>0
            seen.add(tuple(order));count+=weight
            for (i,j),h in hist.items():
                left,right=sorted((order.index(i),order.index(j)))
                h[sum(parts[t] for t in order[left+1:right])]+=weight
        E={ij:V.coeff(n,[(t,v) for gap,w in hist[ij].items() for t,v in
                         ((gap+parts[ij[0]],w),(gap+parts[ij[1]],w),(gap,-w),(gap+parts[ij[0]]+parts[ij[1]],-w))]) for ij in hist}
        L=2*count;cert=obj['cert'];restrictions=[]
    else:
        assert tuple(obj['core'])==tuple(core) and tuple(obj['caps'])==tuple(caps)
        p,cert,restrictions,bad=obj['record']
        assert tuple(p)==rep and bad is None
        L,E=V.cycle_edges(parts,restrictions)
    oldF,oldE=V.f_rows,V.cycle_edges
    try:
        V.f_rows=lambda _:rows;V.cycle_edges=lambda p,r:(L,E)
        return V.verify_case(parts,cert,restrictions)
    finally: V.f_rows=oldF;V.cycle_edges=oldE

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('file',type=Path)
    cli.add_argument('--core',required=True,type=int,nargs='+')
    cli.add_argument('--caps',required=True,type=int,nargs='+')
    cli.add_argument('--values',type=int,nargs='+')
    cli.add_argument('--dilation',type=int,default=1)
    args=cli.parse_args()
    print(replay(args.file,args.core,args.caps,args.values,args.dilation))
