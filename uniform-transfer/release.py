"""Package an atomic SQLite backup and standard reconstruction files by total."""
import argparse
import hashlib
import json
from pathlib import Path
import sqlite3
import tempfile
import time
from zipfile import ZipFile,ZIP_DEFLATED
import run

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

def build(n,src,out):
    start=time.monotonic()
    out.mkdir(parents=True,exist_ok=True)
    name=f'n{n}.sqlite'
    with tempfile.TemporaryDirectory(dir=out) as work:
        work=Path(work);dbfile=work/name
        with sqlite3.connect(f'file:{src/name}?mode=ro',uri=True) as source,sqlite3.connect(dbfile) as db:
            source.backup(db)
            db.execute('PRAGMA journal_mode=DELETE')
            expected={run.partition_key(p) for group in run.records(n).values() for p in group}
            stored=set()
            done=set()
            cuts=singletons=0
            for key,blob,sha,flag,c,s in db.execute('SELECT p,data,sha,verified,cuts,singletons FROM cases'):
                if key not in expected or hashlib.sha256(blob).hexdigest()!=sha:raise ValueError(key)
                stored.add(key)
                if flag:
                    p=key.split(',')
                    if (c,s)!=(2**(len(p)-1)-1-len(p),len(p)):raise ValueError(key)
                    done.add(key);cuts+=c;singletons+=s
            info={'total':n,'counts_by_length':{k:run.expected_count(n,k) for k in run.LENGTHS},
                  'generated':len(stored),'marked_exact_replay':len(done),'expected':len(expected),
                  'remaining':sorted(expected-done),'proper_cuts':cuts,'singletons':singletons,
                  'timings_seconds':[list(row) for row in db.execute('SELECT * FROM timing ORDER BY k,phase')],
                  'partition_keys':'increasing decimal parts separated by commas, no spaces',
                  'cut_mask':'bit i indexes part i, omit final label; singleton complement included',
                  'f_row_index':'0-based lexicographic positive a<=b<=c<=d, sum=n',
                  'resume':f'python -Bu research.py resume {n} {n} --workers 3',
                  'audit':f'python -Bu research.py audit {n} {n} --workers 3'}
        archive=work/f'symmetric-f-{n}-checkpoint.zip'
        srcfiles=['run.py','research.py','generate.py','single_mask.py','exact_replay.py','README.md','release.py','explicit_replay.py','compressed_replay.py','specialize_family.py','formal_rows.py','compressed_audit.py','freeze_graphs.py','failed_case.py','pointwise.py','pair_slice.py']
        if n>=75:
            srcfiles+=sorted({p.name for pattern in ('tail-*.json.gz','multi-*.json.gz','mixture-*free-*.json.gz','three-free-mixture.json.gz') for p in run.ROOT.glob(pattern)})
            srcfiles.append('staircase78.json.gz')
        info['sha256']={name:digest(dbfile)}
        with ZipFile(archive,'w',ZIP_DEFLATED,compresslevel=1) as z:
            z.write(dbfile,name)
            for key in srcfiles:
                path=run.ROOT/key;info['sha256'][key]=digest(path);z.write(path,key)
            info['packaging_seconds_before_crc']=time.monotonic()-start
            z.writestr('checkpoint.json',json.dumps(info,indent=2))
        with ZipFile(archive) as z:
            if z.testzip():raise ValueError('CRC failure')
        target=out/archive.name
        archive.replace(target)
        print(target,len(done),len(expected),digest(target),flush=True)
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('n',type=int,nargs='+')
    cli.add_argument('--source',type=Path,default=run.ROOT)
    cli.add_argument('--out',type=Path,default=run.ROOT.parent/'symmetric-f-releases')
    args=cli.parse_args()
    for n in args.n:build(n,args.source,args.out)
