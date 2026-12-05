"""Replay a universal tail certificate with the Python standard library only."""
import argparse
import gzip
from pathlib import Path
import exact_replay as V


def replay(path):
    with gzip.open(path,'rb') as stream:
        p,proof,restrict,bad = V.read_record(stream.read())
    if not all(type(i) is int and i>0 for i in p) or bad is not None:
        raise ValueError('invalid input')
    s=sum(p[:-1])
    if p[-1]!=s+1 or not (isinstance(restrict,list) and len(set(restrict))==len(restrict)):
        raise ValueError('invalid universal representative')
    if any(type(m) is not int or not 0<m<2**(len(p)-1)-1 for m in restrict):
        raise ValueError('invalid restricted cut')
    n=2*s+1
    # Reconstruct the exact lexicographic order used in the published verifier.
    rows={}
    for a in range(1,n):
        for b in range(a,n):
            for c in range(b,n):
                d=n-a-b-c
                if c<=d: rows[a,b,c,d]=len(rows)
    mapping=[]
    for a in range(1,s+1):
        for b in range(a,s+1):
            for c in range(b,s+1):
                if a+b+c<=s:
                    mapping.append(rows[a,b,c,n-a-b-c])
    converted={}
    for key,(den,terms) in proof.items():
        if any(type(j) is not int or not 0<=j<len(mapping) for j,w in terms):
            raise ValueError('invalid local triple')
        converted[key]=[den,[(mapping[j],w) for j,w in terms]]
    result=V.verify_case(tuple(p),converted,restrict)
    if result != (2**(len(p)-1)-1-len(p),len(p)):
        raise ValueError('incomplete formal cut coverage')
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('files',nargs='+',type=Path)
    for path in parser.parse_args().files:
        print(path.name,*replay(path),flush=True)
