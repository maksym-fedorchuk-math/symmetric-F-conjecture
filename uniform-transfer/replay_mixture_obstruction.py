"""Expand the symmetrized dual ray and test EVERY individual adjacent cyclic order."""
from itertools import combinations,permutations
import json
from pathlib import Path
import formal_rows

def replay(path):
    data=json.loads(path.read_text())
    p=tuple(data['parts']);k=len(p);n=sum(p);s=sum(p[:-1])
    tight='terms' in data
    fixed=6 if tight else 4
    assert p==((1,2,3,4,5,6,22,44,88) if tight else (1,2,3,4,11,22,44,88,176))
    free=tuple(range(fixed,k));base=sum(p[:fixed])+1
    local=formal_rows.indices(p[:fixed],(1,)*(len(free)-1))
    terms=data['terms'] if tight else [dict(weight=1,**step) for step in data['steps']]
    if not tight:assert len(terms)==1
    cumul={ij:[0]*(n-p[ij[0]]-p[ij[1]]+1) for ij in combinations(range(k),2)}
    constant=0
    for term in terms:
        w=term['weight'];f=term['f'];m=term['mask']
        assert type(w) is int and w>0 and len(f)==s+1 and f[:2]==[0,0]
        perms=permutations(free) if not tight or data['type']=='symmetrized-adjacent-orders' else [free]
        for perm in perms:
            transform=[]
            for t in range(s+1):
                mask,u=divmod(t,base)
                selected={perm[j] for j in range(len(free)-1) if mask>>j&1}
                if 8 in selected:
                    selected=set(free)-selected;u=base-1-u
                index=u+base*sum(1<<(h-fixed) for h in selected)
                transform.append(f[index])
            assert all(transform[a]+transform[b]+transform[c]+transform[a+b+c]>=
                       transform[a+b]+transform[a+c]+transform[b+c] for a,b,c in local)
            permuted=tuple(range(fixed))+perm
            cut=sum(1<<j for j in range(k) if m>>permuted[j]&1)
            def F(t):return transform[min(t,n-t)]
            side=sum(x for j,x in enumerate(p) if cut>>j&1)
            constant-=2*w*F(side)
            for (i,j),scores in cumul.items():
                if not ((cut>>i)^(cut>>j))&1:continue
                for g in range(len(scores)):
                    scores[g]+=w*(F(g+p[i])+F(g+p[j])-F(g)-F(g+p[i]+p[j]))
    worst=None;count=0
    for order_end in permutations(range(1,k)):
        if order_end[0]>order_end[-1] or (tight and order_end[0]!=1 and order_end[-1]!=1):continue
        order=(0,)+order_end;value=constant;count+=1
        for a in range(k):
            gap=0
            for b in range(a+1,k):
                ij=tuple(sorted((order[a],order[b])))
                value+=cumul[ij][gap];gap+=p[order[b]]
        worst=value if worst is None else max(worst,value)
    assert count==(5040 if tight else 20160) and worst<0
    if tight:assert worst==data['upper_integer']
    return {'nonnegative_terms':len(terms),'orders_checked':count,'largest_score':worst}

if __name__=='__main__':
    for name in ('tight-three-exact-obstruction.json','five-free-exact-obstruction.json'):
        print(name,replay(Path(__file__).with_name(name)),flush=True)
