"""Direct Lemma 5.4 verifier. It knows nothing about cycles, masks used in discovery, or LP."""
from functools import lru_cache
from itertools import combinations
from collections import defaultdict
from math import isqrt
import gzip
import hashlib
import json
from pathlib import Path
import sqlite3
import sys
import time

def require(cond,reason):
    if not cond:raise ValueError(reason)

def strict(n,k,lo=1):
    if k==0:
        if n==0:yield ()
        return
    for a in range(lo,(n-k*(k-1)//2)//k+1):
        for q in strict(n-a,k-1,a+1):
            yield (a,)+q

@lru_cache(None)
def rows(n):
    out=[]
    for a in range(1,n//4+1):
        for b in range(a,(n-a)//3+1):
            for c in range(b,(n-a-b)//2+1):
                d=n-a-b-c;v=defaultdict(int)
                for t,sign in [(a,1),(b,1),(c,1),(d,1),(a+b,-1),(a+c,-1),(b+c,-1)]:
                    j=min(t,n-t)-2
                    if j>=0:v[j]+=sign
                out.append(tuple((j,z) for j,z in v.items() if z))
    return out

def unique(pairs):
    d={}
    for k,v in pairs:
        require(k not in d,'duplicate dictionary key')
        d[k]=v
    return d

def verify(record):
    parts,L,edges,cert=record
    require(type(parts)==list and all(type(v) is int and v>0 for v in parts),'invalid parts')
    require(type(L) is int and L>0 and type(cert)==dict,'invalid scale or cut witnesses')
    k=len(parts);n=sum(parts);dim=n//2-1
    pairs=list(combinations(range(k),2));require(len(edges)==len(pairs),'graph size')
    require(all(len(e)==dim and all(type(z) is int for z in e) for e in edges),'noninteger graph')
    graph=[[None]*k for _ in parts]
    for (i,j),e in zip(pairs,edges):graph[i][j]=graph[j][i]=e
    degree=[]
    for i,mass in enumerate(parts):
        vec=[sum(graph[i][j][t] for j in range(k) if j!=i) for t in range(dim)]
        col=min(mass,n-mass)-2
        require(all(v==(L if t==col else 0) for t,v in enumerate(vec)),('degree',i))
        degree.append(vec)
    # Traverse cuts by flipped vertex, maintaining their actual edge flow.
    flow=[0]*dim;mask=0;mass=0;checked=set();cuts=0;fr=rows(n)
    for step in range(1,1<<(k-1)):
        new=step^(step>>1);i=(new^mask).bit_length()-1
        sign=1 if (new>>i)&1 else -1
        other=mask&~(1<<i)
        delta=degree[i].copy()
        while other:
            bit=other&-other;j=bit.bit_length()-1
            delta=[a-2*b for a,b in zip(delta,graph[i][j])];other-=bit
        flow=[x+sign*y for x,y in zip(flow,delta)]
        mask=new;mass+=sign*parts[i]
        if mask.bit_count() in (1,k-1):continue
        cuts+=1
        vec=flow.copy();col=min(mass,n-mass)-2
        if col>=0:vec[col]-=L
        if not any(vec):continue
        key=str(mask);require(key in cert,('missing cut',mask))
        den,terms=cert[key];require(type(den) is int and den>0,'denominator')
        result=[0]*dim;used=set()
        for j,w in terms:
            require(type(j) is int and 0<=j<len(fr) and j not in used,'F row')
            require(type(w) is int and w>0,'negative or nonintegral numerator')
            for t,z in fr[j]:result[t]+=z*w
            used.add(j)
        require(all(b==den*a for a,b in zip(vec,result)),('cut identity',mask));checked.add(key)
    require(checked==set(cert) and cuts==(1<<(k-1))-1-k,'cut coverage')
    return cuts,k

def audit(path,n):
    start=time.monotonic()
    expected={p for k in range(9,(isqrt(8*n+1)-1)//2+1) for p in strict(n,k)}
    seen=set();cuts=singles=0
    with sqlite3.connect(f'file:{path.resolve()}?mode=ro',uri=True) as db:
        for key,blob,digest in db.execute('SELECT p,data,sha FROM proofs'):
            require(hashlib.sha256(blob).hexdigest()==digest,'record digest')
            obj=json.loads(gzip.decompress(blob),object_pairs_hook=unique);p=tuple(obj[0])
            require(p in expected and p not in seen and key==','.join(map(str,p)),'partition coverage')
            c,k=verify(obj);cuts+=c;singles+=k;seen.add(p)
    require(seen==expected,('incomplete total',n,len(expected-seen)))
    print(json.dumps(dict(n=n,cases=len(seen),proper_cuts=cuts,singletons=singles,seconds=time.monotonic()-start)))
if __name__=='__main__':audit(Path(sys.argv[1]),int(sys.argv[2]))
