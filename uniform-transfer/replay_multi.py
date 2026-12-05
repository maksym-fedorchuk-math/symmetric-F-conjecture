"""Independently reconstruct and check carry-free rows. No solver or NumPy required."""
import argparse
import gzip
from itertools import combinations_with_replacement
from pathlib import Path
import exact_replay as V

def replay(path,values=None,dilation=1):
    with gzip.open(path,'rb') as stream:
        data=V.read_record(stream.read())
    core=tuple(data['core'])
    r=data['markers']
    rep,proof,restrict,bad=data['record']
    base=sum(core)+1
    markers=tuple(base<<i for i in range(r))
    s=base*(1<<r)-1
    if not core or any(type(a) is not int or a<=0 for a in core) or type(r) is not int or r<1:
        raise ValueError('invalid core or markers')
    if tuple(rep)!=core+markers+(s+1,) or bad is not None:
        raise ValueError('incorrect representative')
    if type(restrict) is not list or len(set(restrict))!=len(restrict) or any(type(m) is not int or not 0<m<2**(len(rep)-1)-1 for m in restrict):
        raise ValueError('invalid restrictions')
    if values is None: values=markers+(s+1,)
    if len(values)!=r+1 or min(*values,dilation)<1: raise ValueError('invalid specialization')
    parts=tuple(dilation*a for a in core)+tuple(values)
    n=sum(parts)
    def translate(t):
        mask,units=divmod(t,base)
        return units*dilation+sum(values[j] for j in range(r) if mask>>j&1)
    rows=[]
    for a,b,c in combinations_with_replacement(range(1,s+1),3):
        if a+b+c>s: continue
        digits=[divmod(t,base) for t in (a,b,c)]
        if sum(x[1] for x in digits)>=base: continue
        if any(sum((q>>j)&1 for q,u in digits)>1 for j in range(r)): continue
        x,y,z=(translate(t) for t in (a,b,c))
        if n-x-y-z<=0: raise ValueError('nonpositive fourth part')
        row=V.coeff(n,[(x,1),(y,1),(z,1),(n-x-y-z,1),(x+y,-1),(x+z,-1),(y+z,-1)])
        rows.append(tuple((i,v) for i,v in enumerate(row) if v))
    # verify_case checks each coefficient, signs, degrees, denominators and
    # missing/extra cuts against edges independently constructed from parts.
    old=V.f_rows
    try:
        V.f_rows=lambda _: rows
        return V.verify_case(parts,proof,restrict)
    finally:
        V.f_rows=old

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('file',type=Path)
    cli.add_argument('--values',type=int,nargs='+')
    cli.add_argument('--dilation',type=int,default=1)
    args=cli.parse_args()
    print(replay(args.file,args.values,args.dilation))
