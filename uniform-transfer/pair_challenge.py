"""Separate a failed adjacent-cycle weighting from the actual pair-tight slice."""
import gzip
import json
from fractions import Fraction
from math import lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
import adjacent_pair as A
import pair_slice as F

def challenge(p):
    obj=A.discover(p);A.replay(obj)
    if not obj[2]:return False
    m,normalized=obj[2][0];n=sum(p)
    pieces=[0,0]+normalized
    f=[pieces[min(t,n-t)] for t in range(n+1)]
    pairs,rows,sums,equal=F.system(p)
    matrix=np.array(rows);b=np.array([f[t] for t in sums])
    result=linprog(np.zeros(len(pairs)),A_ub=-matrix,b_ub=-b,A_eq=matrix[equal],b_eq=b[equal],bounds=(None,None),method='highs')
    if not result.success:raise ValueError(('uncertified joint LP',result.message))
    w=[Fraction(float(x)).limit_denominator(1000000) for x in result.x]
    den=lcm(*(x.denominator for x in w))
    joint={'parts':p,'f':f,'denominator':den,'edge_numerators':[int(x*den) for x in w]}
    F.check(joint)
    Path('pair-challenge.json').write_text(json.dumps({'failed_template':obj,'successful_slice':joint},separators=(',',':')))
    return True

if __name__=='__main__':
    import sqlite3
    with sqlite3.connect('file:n71.sqlite?immutable=1',uri=True) as db:
        for row, in db.execute("SELECT p FROM cases WHERE k=9 AND restricted=1 AND p LIKE '1,2,%' ORDER BY p"):
            p=tuple(map(int,row.split(',')))
            if challenge(p):print('exact negative and positive controls:',p,flush=True);break
