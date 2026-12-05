"""Replay all stored rational certificates using only Python's standard library."""
from collections import Counter
from functools import lru_cache
from gzip import open as gzopen
from itertools import combinations, permutations
from math import comb, lcm
from pathlib import Path
import json
import sys

SPECIAL = {
    (1,2,3,4,5,6,8,10,12): (21,),
    (1,2,3,4,5,6,8,10,14): (21,),
    (1,2,3,4,6,7,8,10,12): (37,),
    (1,2,3,4,5,6,8,10,16): (21,),
    (1,2,3,4,5,6,8,12,14): (21,),
    (1,2,3,4,6,7,8,10,14): (37,),
    (1,2,3,4,6,8,9,10,12): (69,),
    (1,2,4,5,6,7,8,10,12): (41,),
}

def require(cond, error):
    if not cond:
        raise ValueError(error)

def partitions(total,k,minimum=1):
    if k==0:
        if total==0:
            yield ()
        return
    maximum=(total-k*(k-1)//2)//k
    for a in range(minimum,maximum+1):
        for rest in partitions(total-a,k-1,a+1):
            yield (a,)+rest

def coeff(n, signed_terms):
    v=[0]*(n//2-1)
    for i, sign in signed_terms:
        require(0<=i<=n,("term",n,i))
        c=min(i,n-i)
        if c>=2:
            v[c-2]+=sign
    return v

@lru_cache(None)
def f_rows(n):
    rows=[]
    for a in range(1,n):
        for b in range(a,n):
            for c in range(b,n):
                d=n-a-b-c
                if d>=c:
                    v=coeff(n,[(a,1),(b,1),(c,1),(d,1),(a+b,-1),(a+c,-1),(a+d,-1)])
                    rows.append(tuple((j,x) for j,x in enumerate(v) if x))
    return rows

def cycle_edges(parts, restrict):
    n=sum(parts)
    k=len(parts)
    pairs=list(combinations(range(k),2))
    gaps={e:Counter() for e in pairs}
    if restrict:
        count=0
        for tail in permutations(range(1,k)):
            order=(0,)+tail
            if any(sum(((mask>>u)^(mask>>v))&1
                       for u,v in zip(order,order[1:]+order[:1]))>4 for mask in restrict):
                continue
            count+=1
            for i,u in enumerate(order):
                s=0
                for v in order[i+1:]:
                    gaps[tuple(sorted((u,v)))][s]+=1
                    s+=parts[v]
        require(count>0,("empty cycle family",parts))
        scale=2*count
    else:
        common=lcm(*(comb(k-2,r) for r in range(k-1)))
        scale=2*(k-1)*common
        for i,j in pairs:
            other=[a for u,a in enumerate(parts) if u!=i and u!=j]
            for r in range(k-1):
                for block in combinations(other,r):
                    gaps[i,j][sum(block)]+=common//comb(k-2,r)
    edges={}
    for i,j in pairs:
        a,b=parts[i],parts[j]
        entries=[(t,c) for s,x in gaps[i,j].items()
                       for t,c in ((s+a,x),(s+b,x),(s+a+b,-x),(s,-x))]
        edges[i,j]=coeff(n,entries)
    return scale,edges

def verify_case(parts,cert,restrict):
    n=sum(parts)
    k=len(parts)
    rows=f_rows(n)
    scale,edges=cycle_edges(parts,restrict)
    seen=set()
    proper=singleton=0
    for mask in range(1,1<<(k-1)):
        side=[i for i in range(k) if mask&(1<<i)]
        v=coeff(n,[(sum(parts[i] for i in side),-scale)])
        for (i,j),edge in edges.items():
            if ((mask>>i)^(mask>>j))&1:
                v=[a+b for a,b in zip(v,edge)]
        if len(side) in (1,k-1):
            require(not any(v),("singleton",parts,mask,v))
            singleton+=1
            continue
        proper+=1
        if not any(v):
            continue
        key=str(mask)
        require(key in cert,("missing",parts,mask))
        den,xs=cert[key]
        require(type(den)==int and den>0,("denom",parts,mask,den))
        seen.add(key)
        u=[0]*len(v)
        used=set()
        for i,w in xs:
            require(type(i)==int and 0<=i<len(rows) and i not in used,("row",parts,mask,i))
            require(type(w)==int and w>0,("weight",parts,mask,w))
            used.add(i)
            for j,b in rows[i]:
                u[j]+=w*b
        require(all(a==den*b for a,b in zip(u,v)),("identity",parts,mask,u,v,den))
    require(seen==set(cert),("extra certificate",parts,set(cert)-seen))
    return proper,singleton

def cases(lo, hi, k):
    return {p for n in range(lo, hi+1) for p in partitions(n,k)}

def read_record(line):
    def unique_object(pairs):
        result={}
        for k,v in pairs:
            require(k not in result,("duplicate JSON key",k))
            result[k]=v
        return result
    return json.loads(line, object_pairs_hook=unique_object)

def replay_archive(path, expected, legacy=False):
    seen=set()
    count=Counter()
    with gzopen(path,"rt",encoding="utf-8") as f:
        for line in f:
            record=read_record(line)
            require(type(record)==list and len(record)==(2 if legacy else 4),("record form",path))
            raw,cert=record[:2]
            require(type(raw)==list and all(type(x)==int for x in raw) and type(cert)==dict,
                    ("partition or cut dictionary form",path))
            p=tuple(raw)
            require(p in expected and p not in seen,("unexpected or duplicate partition",path,p))
            if legacy:
                masks=SPECIAL.get(p,())
            else:
                masks,bad=record[2:]
                require(bad is None,("unresolved cuts",path,p,bad))
                require(type(masks)==list,("restriction list required",path,p,masks))
            k=len(p)
            require(all(type(m)==int and 0<m<(1<<(k-1))-1 and m.bit_count()>1 for m in masks)
                    and len(set(masks))==len(masks),("invalid restriction",path,p,masks))
            c,s=verify_case(p,cert,masks)
            require((c,s)==((1<<(k-1))-1-k,k),("cut count",path,p,c,s))
            seen.add(p)
            count[sum(p),k]+=1
    require(seen==expected,("missing partitions",path,len(expected-seen),sorted(expected-seen)[:10]))
    print(path.name, "verified",len(seen),"partitions",flush=True)
    return seen,count

def main():
    import argparse
    parser=argparse.ArgumentParser(description="Exact standard-library replay of symmetric F-inequality certificates through 66.")
    parser.add_argument("--data",type=Path,default=Path(__file__).with_name("certificates"))
    parser.add_argument("--completed-only",action="store_true",help="Verify the six completed archives plus the separate nine-part snapshots through 64; does not certify 66.")
    args=parser.parse_args()
    archives=[
        ("through55.jsonl.gz",cases(45,55,9)|cases(55,55,10),True),
        ("nine56.jsonl.gz",cases(56,56,9),False),
        ("nine57-61.jsonl.gz",cases(57,61,9),False),
        ("ten56.jsonl.gz",cases(56,56,10),True),
        ("ten57-66.jsonl.gz",cases(57,66,10),False),
        ("eleven66.jsonl.gz",cases(66,66,11),False),
    ]
    if args.completed_only:
        archives.extend((f"nine{n}.jsonl.gz",cases(n,n,9),False) for n in range(62,65))
    else:
        archives.append(("nine62-66.jsonl.gz",cases(62,66,9),False))
    seen=set()
    counts=Counter()
    for name,expected,legacy in archives:
        done,count=replay_archive(args.data/name,expected,legacy)
        require(not (seen&done),("partition repeated across archives",name))
        seen|=done
        counts.update(count)
    if not args.completed_only:
        expected={p for k in (9,10,11) for n in range(45,67) for p in partitions(n,k)}
        require(seen==expected,("global partition coverage",len(seen),len(expected)))
    proper=sum(((1<<(k-1))-1-k)*x for (n,k),x in counts.items())
    singletons=sum(k*x for (n,k),x in counts.items())
    if not args.completed_only:
        require((len(seen),proper,singletons)==(3084,808900,27952),
                ("wrong global totals",len(seen),proper,singletons))
    print("n  9-part  10-part  11-part",flush=True)
    for n in range(45,67):
        print(n,*(counts[n,k] for k in (9,10,11)),flush=True)
    print("PARTIAL REPLAY PASSED" if args.completed_only else "FULL REPLAY PASSED",
          len(seen),"partitions;",proper,"proper cuts;",singletons,"singleton equalities.",flush=True)

if __name__=="__main__":
    main()
