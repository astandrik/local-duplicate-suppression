"""Exact integer tests for the dimension r+k construction. Standard library only."""
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random
import json

def require(p, *reason):
    if not p:
        raise AssertionError(reason)


def mult(p, q):
    z = [0] * (len(p) + len(q) - 1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            z[i+j] += x*y
    return z


def poly(roots):
    z = [1]
    for i in roots:
        z = mult(z, [-i,1])
    return z


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def trial(r,k,m,s,extra,seed):
    # Trim unused addresses for small tests, preserving all codewords.
    D = r+k
    require(2*s < D and 1<=k<=r)
    H = poly(range(r))
    records = {}
    names = set()
    collision = {}
    for a in product(range(m),repeat=k):
        x = tuple((j,sum(c*j**b for b,c in enumerate(a))) for j in range(r))
        for sub in combinations(x,k):
            require(sub not in collision, r,k,sub)
            collision[sub]=a
        records[a]=set(x)
        names.update(x)
    for j in range(4+extra):
        g=j%r
        names.add((g,1+max(u for i,u in names if g==i)))
    names=sorted(names)
    n=len(names)
    # epsilon=1/W. L clears all coordinate denominators.
    W=10**(3*r)*(1+max(u for j,u in names))**2
    common=factorial(r-1)
    L=W*common
    T=W**2*L**(D-1)
    params={}
    def centroid(j,u,bad=False):
        deriv=prod(j-i for i in range(r) if i!=j)
        require(common%deriv==0)
        Z=j*L+(-1 if not bad else 1)*u*(common//deriv)
        if not bad:
            params[(j,u)]=Z
        y=[(Z**l)*L**(D-1-l) for l in range(1,D)]
        y[r-1]=prod(Z-i*L for i in range(r))*L**(D-1-r)*W**2
        den=T*T+dot(y,y)
        vec=[2*T*b for b in y]+[T*T-dot(y,y)]
        require(dot(vec,vec)==den*den)
        return vec,den
    C=[centroid(*x) for x in names]
    badC=[centroid(*x,bad=True) for x in names]
    require(len(set(params.values()))==n)

    def vector(P,alpha):
        # Positive overall scaling and additive constants do not affect rankings.
        require(len(P)<=D, len(P), D)
        P=P+[0]*(D-len(P))
        b=P[r]
        for j,x in enumerate(H):
            P[j]-=x*b
        return [b if j==r else P[j]*W**2 for j in range(1,D)]+[P[0]-alpha]

    def strict(c,w,subset):
        chosen,other=None,None
        for x,(v,den) in zip(names,c,strict=True):
            val=dot(w,v)
            if x in subset:
                if chosen is None or val*chosen[1] < chosen[0]*den:
                    chosen=val,den
            elif other is None or val*other[1] > other[0]*den:
                other=val,den
        return chosen[0]*other[1] > other[0]*chosen[1]

    bad=0
    for a,x in records.items():
        P=[-2*W*z for z in mult(H,a)]
        for j,z in enumerate(mult(a,a)):
            P[j]-=z
        w=vector(P,-W*W)
        require(strict(C,w,x),"record",r,k,a)
        bad+=not strict(badC,w,x)
    require(bad>0)
    rng=Random(seed)
    tests=[]
    for p in range(1,s+1):
        if comb(n,p)<=1200:
            tests.extend(combinations(names,p))
        else:
            tests.extend(tuple(rng.sample(names,p)) for _ in range(150))
    # Include probes entirely internal to a cluster whenever possible.
    for j in range(r):
        group=[x for x in names if x[0]==j]
        tests.append(tuple(group[:s]))
    for subset in tests:
        Q=poly(params[x] for x in subset)
        P=[-a*L**j for j,a in enumerate(mult(Q,Q))]
        require(strict(C,vector(P,0),set(subset)),"probe",r,k,subset)
    return dict(r=r,k=k,dimension=D,s=s,n=n,records=len(records),
        reconstructions=len(collision),probes=len(tests),wrong_sign_failures=bad)


if __name__=='__main__':
    cases=[(4,3,2,3),(5,4,2,4),(6,4,2,3),(7,5,2,3),(9,7,2,4),
           (9,5,2,2),(10,7,2,3)]
    print(json.dumps([trial(*case,i,1039+i) for i,case in enumerate(cases)],indent=2))
