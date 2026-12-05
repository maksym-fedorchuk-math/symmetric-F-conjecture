"""Single standard-library entry point for the portable formal-family and slice proofs."""
from collections import Counter
import gzip
import hashlib
import json
from itertools import permutations
from pathlib import Path
import sys
import time
import exact_replay as V
import replay_tail
import replay_multi
import replay_weighted
import replay_pair
import pair_family
import pair_slice
import adjacent_pair
import pair_restricted
import formal_rows
import pointwise
import replay_mixture_obstruction

ROOT=Path(__file__).resolve().parent

def read(path):
    with gzip.open(path,'rb') as stream:return V.read_record(stream.read())

def verify_rounds(path):
    data=json.loads(path.read_text())
    p=data['parts'];n=sum(p);k=len(p)
    expected=(1,2,3,4,5,6,22,44,88)
    assert tuple(p)==expected
    formal=formal_rows.indices(expected[:6],(1,1))
    orders=[(0,)+rest for rest in permutations(range(1,k))]
    masks=[]
    for rd in data['rounds']:
        assert rd['prior_masks']==masks
        L,E=V.cycle_edges(tuple(p),tuple(masks))
        assert rd['scale']==L
        for w in rd['witnesses']:
            m=w['mask'];f=w['formal_function']
            assert m not in masks and len(f)==88 and f[:2]==[0,0]
            assert all(f[a]+f[b]+f[c]+f[a+b+c]>=f[a+b]+f[b+c]+f[a+c] for a,b,c in formal)
            mass=sum(x for i,x in enumerate(p) if m>>i&1)
            slack=-L*f[min(mass,n-mass)]
            for (i,j),v in E.items():
                if ((m>>i)^(m>>j))&1:slack+=sum(a*b for a,b in zip(f[2:],v))
            assert slack==w['scaled_slack']<0
            orders=[o for o in orders if sum(((m>>o[i])^(m>>o[i-1]))&1 for i in range(k))<=4]
            masks.append(m)
        assert len(orders)==rd['remaining_cycles']
    assert not orders
    return len(masks)

def main():
    if not __debug__:raise ValueError('run without -O so all checks are enabled')
    start=time.monotonic()
    manifest=ROOT/'SHA256SUMS.json'
    if manifest.exists():
        for name,digest in json.loads(manifest.read_text()).items():
            if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:raise ValueError(name)
    results={}
    for path in sorted(ROOT.glob('tail-*.json.gz')):results[path.name]=replay_tail.replay(path)
    for path in sorted(ROOT.glob('multi-*.json.gz')):results[path.name]=replay_multi.replay(path)
    path=ROOT/'three-free-mixture.json.gz'
    results[path.name]=replay_weighted.replay(path,(1,2,3,4,5,6),(1,1))
    for path in sorted(set(ROOT.glob('mixture-*free-*.json.gz'))|set(ROOT.glob('tight-mixture-*free-*.json.gz'))):
        fields=path.name.removeprefix('tight-').removesuffix('.json.gz').split('-')
        free=int(fields[1].removesuffix('free'));core=tuple(map(int,fields[2:]))
        if path.name.startswith('tight-'):
            obj=read(path)
            assert '3' not in obj['cert']
            assert all(o[1]==1 or o[-1]==1 for o,w in obj['orders'])
        results[path.name]=replay_weighted.replay(path,core,(1,)*(free-1))
    for path in sorted(ROOT.glob('pair-family-*.json.gz')):results[path.name]=pair_family.replay(path)
    cases=set()
    for path in sorted(ROOT.glob('pair-1-*.json.gz')):
        p=tuple(read(path)[0])
        assert p not in cases
        cases.add(p);results[path.name]=replay_pair.replay(path)
    assert cases==set(V.partitions(71,11))
    pair_slice.check(json.loads((ROOT/'pair-slice-71-fixture.json').read_text()))
    challenge=json.loads((ROOT/'pair-challenge.json').read_text())
    adjacent_pair.replay(challenge['failed_template'])
    pair_slice.check(challenge['successful_slice'])
    results['pair-repaired-71.json.gz']=pair_restricted.replay(read(ROOT/'pair-repaired-71.json.gz'))
    results['failed greedy rule, exact separating functions']=verify_rounds(ROOT/'three-free-rounds.json')
    for name in ('tight-three-exact-obstruction.json','five-free-exact-obstruction.json'):
        results[name]=replay_mixture_obstruction.replay(ROOT/name)
    for path in sorted(ROOT.glob('pointwise-*free.json.gz')):
        data=read(path);core=tuple(data['core']);p=tuple(data['parts'])
        local=formal_rows.indices(core,(1,)*(len(p)-len(core)-1));counts=Counter()
        for entry in data['cases']:
            f=entry['f']
            assert all(f[a]+f[b]+f[c]+f[a+b+c]>=f[a+b]+f[b+c]+f[a+c] for a,b,c in local)
            for key,tight in [('tight',True),('unrestricted',False)]:
                if key in entry:
                    A,b=pointwise.matrices(p,f,tight)
                    assert pointwise.check_one(A,b,entry[key])
                    counts[key+' '+entry[key]['type']]+=1
        results[path.name]=dict(counts)
    print(json.dumps({'results':results,'elapsed_seconds':time.monotonic()-start},indent=2))
if __name__=='__main__':main()
