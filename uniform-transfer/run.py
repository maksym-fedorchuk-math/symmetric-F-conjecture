"""Ascending 71--80 sweep. Restart with python run.py; records and timings survive restarts."""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor,as_completed
import fcntl
import gzip
import hashlib
import json
from math import lcm
from pathlib import Path
from random import Random
import sqlite3
import time
import exact_replay as V

ROOT=Path(__file__).resolve().parent
STEPS=range(71,81)
LENGTHS=(9,10,11,12)


def expected_count(n,k):
    remainder=n-k*(k+1)//2
    if remainder<0: return 0
    counts=[1]+[0]*remainder
    for j in range(1,k+1):
        for x in range(j,remainder+1): counts[x]+=counts[x-j]
    return counts[-1]


def partition_key(p):
    return ','.join(map(str,p))


def staircase(p):
    archive=ROOT/'staircase78.json.gz'
    with gzip.open(archive,'rt') as stream: data=json.load(stream)
    V.require(tuple(data['weights'])==p and data['scale']==55440, 'staircase identity')
    result={}
    for mask,terms in data['certificates']:
        V.require(mask not in result,'duplicate imported mask')
        den=lcm(*(int(q) for _,_,q in terms))
        result[mask]=[den,[[j,int(a)*(den//int(q))] for j,a,q in terms if int(a)]]
    return [p,result,[],None]


def generate(p):
    from generate import discover
    reused=p==tuple(range(1,13))
    from specialize_family import witness as family_witness
    record=staircase(p) if reused else family_witness(p)
    if record is None:
        try:
            record=discover(p,use_pair_formula=True)
        except ValueError as exc:
            from failed_case import diagnose
            evidence=diagnose(p,exc,ROOT)
            raise ValueError(('unresolved discovery',p,str(evidence))) from exc
    explicit=isinstance(record,dict)
    if not explicit and record[2] and len(p)>=11:
        # The proof can be checked from its actual graph, even if enumerating
        # the original cycle measure would be expensive.
        from compressed_replay import restricted_edges
        from itertools import combinations
        scale,edges=restricted_edges(p,tuple(record[2]))
        record={'format':'explicit-graph-v1','cycle_masks':list(record[2]),
                'proof':[list(p),scale,[edges[e] for e in combinations(range(len(p)),2)],record[1]]}
        explicit=True
    restricted=bool(record.get('cycle_masks',[])) if explicit else bool(record[2])
    reused=reused or (explicit and 'source_family' in record)
    blob=gzip.compress(json.dumps(record,separators=(',',':')).encode(),compresslevel=3,mtime=0)
    return blob,hashlib.sha256(blob).hexdigest(),int(restricted),int(reused)


def replay(p,blob,digest):
    V.require(hashlib.sha256(blob).hexdigest()==digest,('stored digest',p))
    data=V.read_record(gzip.decompress(blob))
    if isinstance(data,dict):
        from explicit_replay import verify
        V.require(data.get('format')=='explicit-graph-v1' and tuple(data['proof'][0])==p,('explicit format or partition',p))
        return verify(data['proof'])
    raw,cert,masks,bad=data
    k=len(p)
    V.require(tuple(raw)==p and all(type(v)==int for v in raw) and type(cert)==dict and bad is None,('partition',p))
    V.require(type(masks)==list and len(masks)==len(set(masks)) and
              all(type(m)==int and 0<m<(1<<(k-1))-1 and m.bit_count()>1 for m in masks),('restriction',p))
    cuts,singles=V.verify_case(p,cert,masks)
    V.require((cuts,singles)==((1<<(k-1))-1-k,k),('coverage',p,cuts,singles))
    return cuts,singles


def database(n):
    db=sqlite3.connect(ROOT/f'n{n}.sqlite')
    db.execute('PRAGMA journal_mode=WAL')
    db.execute('PRAGMA synchronous=FULL')
    db.executescript("""
    CREATE TABLE IF NOT EXISTS cases (p TEXT PRIMARY KEY, k INTEGER, data BLOB NOT NULL, sha TEXT NOT NULL,
        restricted INTEGER NOT NULL, reused INTEGER NOT NULL, verified INTEGER DEFAULT 0, cuts INTEGER, singletons INTEGER);
    CREATE TABLE IF NOT EXISTS timing (k INTEGER,phase TEXT, cases INTEGER, seconds REAL,PRIMARY KEY(k,phase));
    """)
    return db


def phase(db,pool,n,batch,kind,force=False):
    if not batch: return
    k=len(batch[0]); start=time.monotonic(); last=start; pending={}
    for p in batch:
        row=db.execute('SELECT sha, verified FROM cases WHERE p=?',(partition_key(p),)).fetchone()
        if kind=='generate':
            if row is None: pending[pool.submit(generate,p)]=p
        elif row is not None and (force or not row[1]):
            blob=db.execute('SELECT data FROM cases WHERE p=?',(partition_key(p),)).fetchone()[0]
            pending[pool.submit(replay,p,blob,row[0])]=p
    if not pending: return
    failed=[]
    for f in as_completed(pending):
        p=pending[f]; key=partition_key(p)
        try: value=f.result()
        except Exception as err:
            print('FAILED',n,kind,p,repr(err),flush=True)
            failed.append((p,repr(err)))
            continue
        with db:
            if kind=='generate':
                db.execute('INSERT INTO cases(p,k,data,sha,restricted,reused) VALUES (?,?,?,?,?,?)',(key,k,*value))
            else:
                db.execute('UPDATE cases SET verified=1,cuts=?,singletons=? WHERE p=?',(*value,key))
            now=time.monotonic()
            if not force:
                db.execute('INSERT INTO timing VALUES (?,?,1,?) ON CONFLICT(k,phase) DO UPDATE SET cases=cases+1,seconds=seconds+excluded.seconds',(k,kind,now-last))
            last=now
    if failed: raise RuntimeError(('unresolved batch',n,kind,failed))
    print(n,k,kind,len(pending),round(time.monotonic()-start,3),'seconds',flush=True)


def records(n):
    groups={}
    for k in LENGTHS:
        items=list(V.partitions(n,k))
        V.require(len(set(items))==len(items)==expected_count(n,k),('enumeration',n,k))
        Random(100*n+k).shuffle(items)
        groups[k]=items
    return groups


def verify_total(n,db,groups):
    expected={partition_key(p) for g in groups.values() for p in g}
    seen={r[0] for r in db.execute('SELECT p FROM cases WHERE verified=1')}
    V.require(seen==expected and db.execute('SELECT COUNT(*) FROM cases').fetchone()[0]==len(expected),('total coverage',n))
    cnt,cuts,singles,restricted,reused=db.execute('SELECT COUNT(*),SUM(cuts),SUM(singletons),SUM(restricted),SUM(reused) FROM cases').fetchone()
    V.require(cuts==sum(len(g)*((1<<(k-1))-1-k) for k,g in groups.items()) and
              singles==sum(len(g)*k for k,g in groups.items()),('total cuts',n))
    summary=dict(n=n,cases=cnt,by_length={k:len(g) for k,g in groups.items()},proper_cuts=cuts,singletons=singles,
                 restricted=restricted,reused=reused,phase_seconds=dict(db.execute('SELECT phase,SUM(seconds) FROM timing GROUP BY phase')))
    temp=ROOT/f'verified_{n}.tmp'
    temp.write_text(json.dumps(summary,indent=2)+'\n')
    temp.replace(ROOT/f'verified_{n}.json')
    print('VERIFIED',json.dumps(summary),flush=True)


def process(n,pool,force=False):
    groups=records(n); db=database(n)
    try:
        # A small, reproducible sample of each length goes first. Every sample is production work.
        pilots={k:(12 if k==9 else 6 if k==10 else 3 if k==11 else 1) for k in LENGTHS}
        batches=[g[:pilots[k]] for k,g in groups.items()]
        for k,g in groups.items():
            batches.extend(g[i:i+30] for i in range(pilots[k],len(g),30))
        for batch in batches:
            if not force: phase(db,pool,n,batch,'generate')
            phase(db,pool,n,batch,'replay',force)
        verify_total(n,db,groups)
    finally: db.close()


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--replay-only',type=int,choices=STEPS)
    cli.add_argument('--workers',type=int,choices=range(1,9),default=3)
    args=cli.parse_args()
    with (ROOT/'sweep.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        target=[args.replay_only] if args.replay_only else STEPS
        V.require(sum(expected_count(n,k) for n in STEPS for k in LENGTHS)==43630,'range total')
        print('START',list(target),'workers',args.workers,flush=True)
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            for n in target: process(n,pool,bool(args.replay_only))

