"""Exact independent checks. Run with python -B replay.py."""
from collections import Counter
from math import prod
from itertools import combinations
U=(1<<11)-1
blocks={sum(1<<((i+j)%11) for i in (1,3,4,5,9)) for j in range(11)}
def coeff(m):
    k=m.bit_count()
    return max(0,k-6)+int(m in blocks or k==6 and (U^m in blocks or any(m&b==b for b in blocks)))
f=[coeff(i) for i in range(U+1)]
def val(m):
    return f[m if m<=U else ((2*U+1)^m)]
hist=Counter()
def visit(i,groups):
    if i==12:
        if len(groups)==4:
            a,b,c,d=groups
            hist[sum(map(val,groups))-sum(val(a|j) for j in (b,c,d))]+=1
        return
    for j in range(len(groups)):
        groups[j]+=1<<i
        visit(i+1,groups)
        groups[j]-=1<<i
    if len(groups)<4:visit(i+1,groups+[1<<i])
visit(0,[])
assert sum(hist.values())==611501 and min(hist)>=0
pairs=((3,5),(4,6),(7,10),(8,9))
edges={(a,b):-1 for a,b in pairs}
for pair in pairs:
    for i in pair:edges[i,11]=1
gaps=Counter()
for m in range(0,1<<11,2):
    cut=sum(w for (i,j),w in edges.items() if ((m>>i)^(m>>j))&1)
    both=sum((m>>i)&(m>>j)&1 for i,j in pairs)
    assert cut==2*both and both>=f[m]
    gaps[both-f[m]]+=1
assert sum(gaps.values())==1024 and f[U^1]==4
assert all(sum(w for edge,w in edges.items() if i in edge)==(8 if i==11 else 0) for i in range(1,12))
ps=(3,2,5,7,11,13,17,19,23,29,31);P=prod(ps)
weights=[(P//p*pow(P//p,-1,p)*(2 if j==0 else 1))%P for j,p in enumerate(ps)]
weights.append(weights[0]-1)
assert len(set(weights))==12 and min(weights)>0 and sum(weights)==6*P==1203362940780
for mask in range(2048):
    mass=sum(weights[i] for i in range(11) if mask>>i&1)
    assert all(bool(mass%p)==bool(mask>>i&1) for i,p in enumerate(ps))
print('F-degree histogram',sorted(hist.items()),'cut slack histogram',sorted(gaps.items()),'masses',weights)
