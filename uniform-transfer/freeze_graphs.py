"""Convert old implicit witnesses to portable, directly replayable graph records."""
import gzip
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sqlite3
import sys
import exact_replay as V
import compressed_replay as C

def freeze(source,dest):
    if source.resolve()==dest.resolve():raise ValueError('use a separate destination')
    with sqlite3.connect(f'file:{source.resolve()}?mode=ro',uri=True) as old,sqlite3.connect(dest) as db:
        db.execute('CREATE TABLE IF NOT EXISTS proofs(p TEXT PRIMARY KEY,data BLOB NOT NULL,sha TEXT NOT NULL,source_sha TEXT NOT NULL)')
        existing=dict(db.execute('SELECT p,source_sha FROM proofs'))
        for key,blob,sha in old.execute('SELECT p,data,sha FROM cases ORDER BY p'):
            if existing.get(key)==sha:continue
            if hashlib.sha256(blob).hexdigest()!=sha:raise ValueError(('source digest',key))
            record=V.read_record(gzip.decompress(blob))
            if isinstance(record,dict):
                if record.get('format')!='explicit-graph-v1':raise ValueError(key)
                p,L,edges,cert=record['proof']
            else:
                p,cert,masks,bad=record
                if bad is not None:raise ValueError(key)
                L,E=C.restricted_edges(tuple(p),tuple(masks)) if masks else V.cycle_edges(tuple(p),())
                edges=[E[ij] for ij in combinations(range(len(p)),2)]
            if key!=','.join(map(str,p)):raise ValueError(key)
            out=gzip.compress(json.dumps([p,L,edges,cert],separators=(',',':')).encode(),compresslevel=2,mtime=0)
            with db:db.execute('INSERT OR REPLACE INTO proofs VALUES(?,?,?,?)',(key,out,hashlib.sha256(out).hexdigest(),sha))
if __name__=='__main__':freeze(Path(sys.argv[1]),Path(sys.argv[2]))
