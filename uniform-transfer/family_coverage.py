"""Count only strict tuples whose remaining parts are a certified scaled core."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
import gzip
import exact_replay as V
from replay_tail import replay
from replay_multi import replay as replay_multi
from replay_weighted import replay as replay_weighted

def primitive(parts):
    d=gcd(*parts)
    return tuple(x//d for x in parts)

def coverage(first,last,directory):
    proved=set()
    for path in sorted(directory.glob('tail-*.json.gz')):
        replay(path)
        with gzip.open(path,'rt') as data:
            core=json.load(data)[0][:-1]
        # A certificate for d0*x only covers multiples of that specific core.
        proved.add((tuple(sorted(core)),1))
    for path in sorted(directory.glob('multi-*.json.gz')):
        replay_multi(path)
        with gzip.open(path,'rt') as data:
            obj=json.load(data)
        proved.add((tuple(sorted(obj['core'])),obj['markers']+1))
    mixture=directory/'three-free-mixture.json.gz'
    if mixture.exists():
        core=(1,2,3,4,5,6)
        replay_weighted(mixture,core,(1,1))
        proved.add((core,3))
    for path in sorted(directory.glob('mixture-*free-*.json.gz')):
        fields=path.name.removesuffix('.json.gz').split('-')
        free=int(fields[1].removesuffix('free'))
        core=tuple(map(int,fields[2:]))
        replay_weighted(path,core,(1,)*(free-1))
        proved.add((core,free))
    out={}
    for n in range(first,last+1):
        lengths={}
        for k in range(9,(isqrt(8*n+1)-1)//2+1):
            covered=[]
            missing=[]
            for p in V.partitions(n,k):
                ok=False
                for core,free in proved:
                    if len(core)+free!=k: continue
                    for d in range(1,p[-1]//core[-1]+1):
                        if all(d*v in p for v in core):
                            ok=True
                            break
                    if ok: break
                (covered if ok else missing).append(p)
            lengths[k]={'total':len(covered)+len(missing),'covered':len(covered),
                        'missing_sha256':sha256(json.dumps(missing,separators=(',',':')).encode()).hexdigest()}
        out[n]=lengths
    return out

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('first',type=int)
    cli.add_argument('last',type=int)
    cli.add_argument('--dir',type=Path,default=Path(__file__).resolve().parent)
    args=cli.parse_args()
    print(json.dumps(coverage(args.first,args.last,args.dir),indent=2))
