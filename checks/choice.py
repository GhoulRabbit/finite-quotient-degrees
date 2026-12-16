"""Checks for the product theorem. Run with Python 3.11 or later, without -O."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial, isqrt, lcm
from random import Random

count = Counter()
def primes(n):
    return [i for i in range(2,n+1) if all(i % k for k in range(2,isqrt(i)+1))]
def valuation(d,p):
    assert d > 0
    k=0
    while d%p==0:
        d //= p
        k += 1
    return k
def D(s):
    return factorial(s+2)
def row(j):
    return 1+valuation(j,2)
@cache
def beta(i,p,e):
    assert e>=1
    return sum(p**(j*j) for j in range(1,isqrt(e-1)+1) if row(j)==i)
@cache
def b(i,s,depth=2):
    u,m=0,1
    for p in primes(s+2):
        e=depth*valuation(D(s),p)
        q=p**e
        u += m*((beta(i,p,e)-u)*pow(m,-1,q)%q)
        m *= q
    assert 0 <= u < m == D(s)**depth
    return u
def val_x(i,p,e,k):
    return (beta(i,p,e)+int(i<=k)) % (p**e)
def div_image(i,s,p,e,depth=2):
    # Only called at a deleted index, where the two unit steps cancel.
    v=valuation(D(s),p)
    raw=beta(i,p,e+v)-beta(i+1,p,e+v)-b(i,s,depth)+b(i+1,s,depth)
    assert raw%(p**v)==0
    return (raw//(p**v))*pow(D(s)//(p**v),-1,p**e) % (p**e)
def read_check():
    for h in range(1,90):
        assert b(0,h)==0 and b(h,h)%h==0
        for i in range(h+1):
            for off in (0,1,7,19):
                assert (b(i,h+off)-b(i,h))%h==0
                count['residue at arbitrary group order']+=1
    # Enumerate all finite lists in cyclic tables of small orders. The
    # implication only concerns deleted positions, not where a jump occurs.
    for h in range(2,7):
        for first in range(1,h):
            for mid in product(range(h),repeat=h-1):
                x=(first,)+mid+(0,)
                adj=[(v-b(i,h)*first)%h for i,v in enumerate(x)]
                jumps=[i for i in range(h) if adj[i]!=adj[i+1]]
                assert jumps
                for i in jumps:
                    s=h+2*i+3
                    assert (x[i]-x[i+1]-(b(i,s)-b(i+1,s))*first)%h != 0
                count['finite lists with a visible first entry']+=1
def tail_check():
    # Precision D_s at s=1 would not force the divided coordinate to be even.
    assert div_image(0,1,2,1,depth=1)==1 and div_image(0,1,2,1)==0
    for p in (2,3,5,7,11):
        for e in range(1,8):
            q=p**e
            for s in range(p*e+4):
                for i in range(s+1):
                    u=div_image(i,s,p,e)
                    assert (D(s)*u-beta(i,p,e)+beta(i+1,p,e)+b(i,s)-b(i+1,s))%q==0
                    if s>=p*e: assert u==0
                    assert div_image(i,s,p,e+2)%q==u
                    count['divided coordinates and two extra digits']+=1
            for k in (0,1,3,7):
                for i in range(max(e,k)+6):
                    if i>max(e,k): assert val_x(i,p,e,k)==0
                    jump=val_x(i,p,e,k)-val_x(i+1,p,e,k)-beta(i,p,e)+beta(i+1,p,e)
                    assert jump%q==int(i==k)
                    count['step changes']+=1
def expression_check():
    # Compare evaluations of the same marked expression before and after
    # exact rational elimination. Probe cancellation of denominators.
    rng=Random(81016)
    for p in (2,3,5,7):
        for _ in range(600):
            k=rng.randrange(0,6)
            e=rng.randrange(1,8)
            a=[rng.randrange(-8,9) for _ in range(7)]
            x=list(map(Fraction,a))
            lhs=sum(t*val_x(i,p,e,k) for i,t in enumerate(a))
            for _ in range(4):
                i=rng.choice([j for j in range(6) if j!=k])
                s=rng.randrange(i,11)
                u=rng.choice((-3,-1,1,2))
                lhs+=u*div_image(i,s,p,e)
                z=Fraction(u,D(s))
                x[i]+=z
                x[i+1]-=z
                x[0]-=z*(b(i,s)-b(i+1,s))
            den=lcm(*(t.denominator for t in x))
            coeff=[int(t*den) for t in x]
            v=valuation(den,p)
            rhs=sum(t*val_x(i,p,e+v,k) for i,t in enumerate(coeff))
            assert (lhs*den-rhs)%p**(e+v)==0
            count['rational versus marked expressions']+=1
    for p in (2,3,5):
        for u in product(range(-2,3),repeat=4):
            if not any(u): continue
            M=sum(map(abs,u)); r=max(i for i,c in enumerate(u) if c)
            K=M+2**r
            e=(K+1)**2
            for k in (0,1,2,3,9):
                assert sum(c*val_x(i,p,e,k) for i,c in enumerate(u))%p**e
                count['explicit precision, all tested step positions']+=1
if __name__=='__main__':
    if not __debug__: raise SystemExit('Please enable assertions.')
    read_check();tail_check();expression_check()
    for k,n in sorted(count.items()): print(f'{k}: {n}')
    print('PASS')
