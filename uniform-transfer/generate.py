"""Discover sparse nonnegative F-row witnesses using the reusable HiGHS simplex model."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, islice
from math import comb, gcd, lcm
import numpy as np
from scipy.optimize import linprog
from scipy.optimize._highspy._core import _Highs, HighsModelStatus, kHighsInf
from scipy.sparse import csr_matrix


@lru_cache(1)
def model(n):
    rows = []
    for a in range(1, n//4+1):
        for b in range(a, (n-a)//3+1):
            for c in range(b, (n-a-b)//2+1):
                d = n-a-b-c
                v = [0]*(n//2-1)
                for size, sign in [(a,1),(b,1),(c,1),(d,1),(a+b,-1),(b+c,-1),(a+c,-1)]:
                    coord = min(size,n-size)
                    if coord >= 2:
                        v[coord-2] += sign
                rows.append(v)
    A = np.asarray(rows,dtype=np.int64).T.copy()
    sparse_rows = [tuple((i,x) for i,x in enumerate(row) if x) for row in rows]
    solver = _Highs()
    for key,value in [('output_flag',False),('threads',1),('solver','simplex'),('presolve','off')]:
        solver.setOptionValue(key,value)
    m,p = A.shape
    empty=np.empty(0,np.int32)
    solver.addCols(p,np.zeros(p),np.zeros(p),np.full(p,kHighsInf),0,empty,empty,np.empty(0))
    B=csr_matrix(A,dtype=np.float64)
    solver.addRows(m,np.zeros(m),np.zeros(m),B.nnz,B.indptr[:-1],B.indices,B.data)
    return A,sparse_rows,solver


def exact_solution(A,b,support):
    # Fraction-free elimination on the candidate basis, then rational back-substitution.
    M=A[:,support].tolist()
    for row, rhs in zip(M,b):
        row.append(rhs)
    t=len(support)
    previous=1
    for i in range(t):
        j=next(j for j in range(i,len(M)) if M[j][i])
        M[i],M[j]=M[j],M[i]
        pivot=M[i][i]
        for row in M[i+1:]:
            coeff=row[i]
            for k in range(i+1,t+1):
                row[k]=(row[k]*pivot-coeff*M[i][k])//previous
            row[i]=0
        previous=pivot
    x=[Fraction(0)]*t
    for i in range(t-1,-1,-1):
        x[i]=(M[i][-1]-sum(M[i][j]*x[j] for j in range(i+1,t)))/Fraction(M[i][i])
    return x


@lru_cache(384)
def witness(n,b):
    A, rows, solver=model(n)
    divisor=gcd(*b)
    target=tuple(x//divisor for x in b)
    rhs=np.asarray(target,dtype=np.float64)
    for i,v in enumerate(rhs): solver.changeRowBounds(i,v,v)
    solver.run()
    for attempt in range(3):
        if attempt==0:
            if solver.getModelStatus()!=HighsModelStatus.kOptimal: continue
            x=np.asarray(solver.getSolution().col_value)
        else:
            # A fresh interior-point solve with rescaled RHS can recover a basis
            # when dual simplex reports an unknown model status on a degenerate cone.
            factor=1 if attempt==1 else max(1,max(map(abs,target)))
            method='highs-ds' if attempt==1 else 'highs-ipm'
            fit=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=rhs/factor,bounds=(0,None),method=method)
            if not fit.success:
                if fit.status==2: return None
                continue
            x=fit.x*factor
        support=np.flatnonzero(x>1e-9).tolist()
        approx=[Fraction(float(x[j])).limit_denominator(10000) for j in support]
        for exact in [False,True]:
            try: weights=exact_solution(A,target,support) if exact else approx
            except (StopIteration,ZeroDivisionError): break
            if any(w<0 for w in weights): continue
            denominator=lcm(*(w.denominator for w in weights))
            numerators=[int(w*denominator) for w in weights]
            check=[0]*len(b)
            for i,w in zip(support,numerators):
                for j,val in rows[i]: check[j]+=w*val
            if all(v==denominator*t for v,t in zip(check,target)):
                return [denominator,[[i,w*divisor] for i,w in zip(support,numerators) if w]]
    # Unknown or unreconstructible is a discovery failure only. Try a new
    # cycle measure; a certificate is accepted solely after exact verification.
    return None


@lru_cache(4)
def masks(k):
    pairs=list(combinations(range(k),2))
    sides=np.arange(1,1<<(k-1),dtype=np.int64)[:,None] >> np.arange(k) & 1
    crossing=np.asarray([sides[:,i]^sides[:,j] for i,j in pairs]).T
    return pairs,sides,crossing


def uniform_gaps(p):
    k,n=len(p),sum(p)
    common=lcm(*(comb(k-2,r) for r in range(k-1)))
    hist=[]
    for i,j in masks(k)[0]:
        dp=np.zeros((k-1,n+1),dtype=np.int64)
        dp[0,0]=1
        for h,a in enumerate(p):
            if h not in (i,j): dp[1:,a:]+=dp[:-1,:-a].copy()
        hist.append(np.asarray([common//comb(k-2,r) for r in range(k-1)])@dp)
    return 2*(k-1)*common,hist


def restricted_gaps(p,restrict):
    k,n=len(p),sum(p)
    pairs=masks(k)[0]
    hist=np.zeros((k*k,n+1),dtype=np.int64)
    count=0
    stream=permutations(range(1,k))
    labels=np.asarray(p)
    while batch:=list(islice(stream,16384)):
        orders=np.zeros((len(batch),k),dtype=np.int32)
        orders[:,1:]=batch
        for mask in restrict:
            side=(mask>>orders)&1
            orders=orders[np.count_nonzero(side!=np.roll(side,1,axis=1),axis=1)<=4]
            if not len(orders): break
        if not len(orders): continue
        count+=len(orders)
        S=np.cumsum(labels[orders],axis=1)
        for i,j in pairs:
            a,b=orders[:,i],orders[:,j]
            idx=np.minimum(a,b)*k+np.maximum(a,b)
            hist+=np.bincount(idx*(n+1)+S[:,j-1]-S[:,i],minlength=hist.size).reshape(hist.shape)
    if not count: raise ValueError('No cycles satisfy restrictions')
    return 2*count,[hist[i*k+j] for i,j in pairs]


def pair_cut_witness(p,pair,gaps,lookup):
    # Each cycle with both intervening arcs nonempty contributes precisely
    # the F row of the two vertex masses and the two arc masses.
    a,b=(p[i] for i in pair)
    remaining=sum(p)-a-b
    counts={}
    entries=gaps.items() if isinstance(gaps,dict) else enumerate(gaps)
    for gap,freq in entries:
        if freq and 0<gap<remaining:
            j=lookup[tuple(sorted((a,b,int(gap),remaining-int(gap))))]
            counts[j]=counts.get(j,0)+2*int(freq)
    return [1,sorted(counts.items())]


def discover(p,*,use_pair_formula=False):
    k,n=len(p),sum(p)
    pairs,sides,crossing=masks(k)
    restrict=()
    if use_pair_formula:
        from specialize_family import row_index
        lookup=row_index(n)
    for _ in range(12):
        if restrict and k>=10:
            from compressed_replay import restricted_edges
            scale,forms,hmap=restricted_edges(p,restrict,True)
            hist=[hmap[e] for e in pairs]
            edges=np.asarray([forms[e] for e in pairs],dtype=np.int64)
        else:
            scale,hist=restricted_gaps(p,restrict) if restrict else uniform_gaps(p)
            edges=np.zeros((len(pairs),n//2-1),dtype=np.int64)
            for e,(i,j) in enumerate(pairs):
                for gap in np.flatnonzero(hist[e]):
                    for t,sign in [(gap+p[i],1),(gap+p[j],1),(gap+p[i]+p[j],-1),(gap,-1)]:
                        col=min(t,n-t)
                        if col>=2: edges[e,col-2]+=sign*hist[e][gap]
        slacks=crossing@edges
        sums=sides@np.asarray(p)
        cols=np.minimum(sums,n-sums)
        active=np.flatnonzero(cols>=2)
        slacks[active,cols[active]-2]-=scale
        cert={}; bad=[]
        for mask,row in enumerate(slacks,1):
            if not row.any(): continue
            if mask.bit_count() in (1,k-1): raise ValueError('Nonzero singleton')
            side_size=mask.bit_count()
            if use_pair_formula and min(side_size,k-side_size)==2:
                pairmask=mask if side_size==2 else ((1<<k)-1)^mask
                pair=tuple(i for i in range(k) if pairmask>>i&1)
                solution=pair_cut_witness(p,pair,hist[pairs.index(pair)],lookup)
            else:
                solution=witness(n,tuple(row.tolist()))
            if solution is None: bad.append(mask)
            else: cert[mask]=solution
        if not bad: return [p,cert,restrict,None]
        updated=tuple(sorted(set(restrict).union(bad)))
        if updated==restrict: break
        restrict=updated
    raise ValueError(('unresolved cyclic family',p,restrict,bad))

