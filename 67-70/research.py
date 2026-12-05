"""Resume a private contiguous range or audit saved certificates without modifying them."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import fcntl
import hashlib
import json
import sqlite3
import time
import run
import single_mask
import generate

original_gaps = generate.restricted_gaps

def compressed_gaps(parts, restrictions):
    if len(restrictions) == 1:
        return single_mask.gaps(parts, restrictions[0])
    return original_gaps(parts, restrictions)

generate.restricted_gaps = compressed_gaps

def audit_one(row):
    key, blob, digest = row
    return run.replay(tuple(map(int, key.split(','))), blob, digest)

def audit(n, pool):
    start = time.monotonic()
    with sqlite3.connect(f'file:{run.ROOT}/n{n}.sqlite?mode=ro', uri=True) as db:
        db.execute('BEGIN')
        keys = {r[0] for r in db.execute('SELECT p FROM cases')}
        expected = {run.partition_key(p) for group in run.records(n).values() for p in group}
        if keys != expected:
            raise ValueError(('incomplete partition set', n, len(expected-keys), len(keys-expected)))
        rows = db.execute('SELECT p,data,sha FROM cases ORDER BY p')
        cuts = singles = cases = 0
        while batch := rows.fetchmany(32):
            for c,s in pool.map(audit_one,batch):
                cuts += c
                singles += s
                cases += 1
    print(json.dumps(dict(n=n,cases=cases,cuts=cuts,singletons=singles,seconds=time.monotonic()-start)),flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('operation',choices=['resume','audit'])
    parser.add_argument('first',type=int)
    parser.add_argument('last',type=int)
    parser.add_argument('--workers',type=int,default=3)
    args = parser.parse_args()
    if not 45 <= args.first <= args.last <= 90 or not 1 <= args.workers <= 8:
        parser.error('use totals 45..90 and 1..8 workers')
    with ProcessPoolExecutor(args.workers) as pool:
        if args.operation == 'audit':
            for n in range(args.first,args.last+1):
                audit(n,pool)
        else:
            with (run.ROOT/'sweep.lock').open('a') as lock:
                fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
                for n in range(args.first,args.last+1):
                    run.process(n,pool)
