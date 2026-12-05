"""Verify the saved formal-cone obstruction without an LP."""
from itertools import combinations_with_replacement, permutations
import json
from pathlib import Path
import exact_replay as V

def replay(path):
    data=json.loads(path.read_text())
    p=tuple(data['representative']); base=sum(data['core'])+1
    s=sum(p[:-1]); n=sum(p); k=len(p)
    scale,edges=V.cycle_edges(p,())
    assert scale==data['scale']
    good=[]
    for a,b,c in combinations_with_replacement(range(1,s+1),3):
        if a+b+c>s:continue
        q,u=divmod(a,base);r,v=divmod(b,base);t,w=divmod(c,base)
        if u+v+w<base and not(q&r or r&t or t&q): good.append((a,b,c))
    masks=[]
    for obs in data['obstruction']:
        f=obs['formal_function'];m=obs['mask'];masks.append(m)
        assert len(f)==s+1 and f[:2]==[0,0]
        assert all(f[a]+f[b]+f[c]+f[a+b+c]>=f[a+b]+f[a+c]+f[b+c] for a,b,c in good)
        side=sum(x for i,x in enumerate(p) if m>>i&1)
        flow=sum(sum(a*b for a,b in zip(edge,f[2:])) for (i,j),edge in edges.items() if ((m>>i)^(m>>j))&1)
        assert flow-scale*f[min(side,n-side)]==obs['scaled_slack']<0
    cycles=0
    for seq in permutations(range(1,k)):
        o=(0,)+seq
        if all(sum(((m>>o[i])^(m>>o[i-1]))&1 for i in range(k))<=4 for m in masks): cycles+=1
    assert cycles==data['surviving_oriented_cycles']
    print(len(masks),'separators;',cycles,'cycles satisfy these masks')
if __name__=='__main__':replay(Path(__file__).with_name('three-free-obstruction.json'))
