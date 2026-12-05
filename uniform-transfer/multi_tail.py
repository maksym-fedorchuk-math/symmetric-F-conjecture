"""Two or more independent free parts via carry-free formal subset masses."""
import argparse
import gzip
from itertools import combinations_with_replacement
import json
from pathlib import Path
import tempfile
import time
import exact_replay as V
import generate as G
import single_mask
import tail


def indices(base,markers):
    stop=base*(1<<markers)-1
    result=[]
    for a in range(1,stop//3+1):
        am,ar=divmod(a,base)
        for b in range(a,(stop-a)//2+1):
            bm,br=divmod(b,base)
            if am&bm or ar+br>=base: continue
            for c in range(b,stop-a-b+1):
                cm,cr=divmod(c,base)
                if (am|bm)&cm or ar+br+cr>=base: continue
                result.append((a,b,c))
    return result


def discover(core,markers):
    base=sum(core)+1
    fixed=core+tuple(base*(1<<i) for i in range(markers))
    stop=sum(fixed)
    rows=indices(base,markers)
    tail.triples=lambda s: rows
    tail.tail_model.cache_clear()
    G.witness.cache_clear()
    G.model=tail.tail_model
    original=G.restricted_gaps
    G.restricted_gaps=lambda p,r: single_mask.gaps(p,r[0]) if len(r)==1 else original(p,r)
    record=G.discover(fixed+(stop+1,))
    return dict(core=core,markers=markers,record=record)

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('markers', type=int)
    cli.add_argument('core',type=int,nargs='+')
    args=cli.parse_args()
    start=time.monotonic()
    obj=discover(tuple(args.core),args.markers)
    path=Path('multi-'+str(args.markers)+'-'+'-'.join(map(str,args.core))+'.json.gz')
    path.write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode(),mtime=0))
    print(path,time.monotonic()-start,flush=True)
