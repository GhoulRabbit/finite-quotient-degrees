"""Finite consistency checks for the constructions in the paper. Python 3.11+."""
from collections import Counter
from functools import cache
from itertools import product
from math import factorial as fact, isqrt
from random import Random
from pathlib import Path
import sys

counts=Counter()
def primes(m):
    return [p for p in range(2,m+1) if all(p%i for i in range(2,isqrt(p)+1))]
def D(k):return fact(k+2)
def theta(p,e):
    """Sum of p^(j^2), including j=0, truncated before p^e."""
    return sum(p**(j*j) for j in range(isqrt(e-1)+1))
@cache
def N(s):
    a=0;m=1
    for p in primes(s+2):
        e=s+1;q=p**e
        a+=m*((theta(p,e)-a)*pow(m,-1,q)%q)
        m*=q
    a+=max(0,(s+1-a+m-1)//m)*m
    assert a>s and all((a-theta(p,s+1))%p**(s+1)==0 for p in primes(s+2))
    return a
def witness(p,a,b):
    assert a or b
    limit=(abs(a)+abs(b)+1)**2
    e=1
    while (a*theta(p,e)+b)%p**e==0:e+=1
    assert e<=limit
    return e
def test_digits():
    for p in primes(19):
        for a,b in product(range(-8,9),repeat=2):
            if not (a or b):continue
            e=witness(p,a,b)
            for s in range(max(e,p),max(e,p)+13):
                assert (a*N(s)+b)%p**e
                counts['persistent affine residues']+=1
def test_stage_windows():
    # F row after whichever marker became active. B row includes t>s.
    for a,b,c in product(range(-6,7), repeat=3):
        for s in range(10):
            if a and abs(c)<s:
                assert a*D(s)+c
            if a and abs(b)<s:
                assert a*N(s)+b
            counts['cancellation windows']+=1
    for s,t,h in product(range(14),range(14),range(1,15)):
        if h<=min(s,t)+2:
            assert D(min(s,t))*N(s)%h==0 and D(s)%h==0
        for loc in ('W','oracle'):
            marker=fact(t+3)
            if loc=='oracle' and h<=t:
                assert marker%h==0
            # With h<=s+2, detecting the permanent z requires a marker.
            for y in range(h):
                for v in range(h):
                    z=(N(s)*y+D(s)*v)%h
                    if h<=s+2 and z:
                        assert y!=0
                    counts['finite cyclic marker tests']+=1
            counts['stage pairs and quotient sizes']+=1
def test_late_quotient():
    for p in (2,3,5,7):
        for t in range(5):
            for a,b,c in product(range(-3,4),repeat=3):
                if not (a or b or c):continue
                if a or b:
                    e=witness(p,a*D(t),b)
                    v,h=1,0
                else:
                    e=witness(p,0,c)
                    v,h=0,1
                q=p**e
                u=D(t)*theta(p,e)*v%q
                assert (a*u+b*v+c*h)%q
                # A factorial need not be divisible by p^e at stage e.
                stop=max(t,p*e,p)
                assert D(stop)%q==0
                for s in range(stop,stop+9):
                    assert (u-D(min(s,t))*N(s)*v-D(s)*h)%q==0
                    counts['late quotients at a known injury']+=1
def valuation(n,p):
    assert n>0
    e=0
    while n%p==0:n//=p;e+=1
    return e
def modulus(p,req):
    vmax=max(valuation(u,p) for u in req)
    m=1
    while m<=2*max(req) or valuation(m,p)<=vmax:m*=p
    prefix=[]
    j=3
    while valuation(fact(j),p)<=vmax:
        prefix.append(fact(j));j+=1
    while any((v-u)%m==0 or (v+u)%m==0 for v in prefix for u in req if v!=u):m*=p
    return m
def test_distances():
    r=Random(523)
    for p in primes(13):
        for k in range(2,11):
            for _ in range(34):
                req=set(r.sample(range(1,100),4)) | {fact(k)}
                m=modulus(p,req)
                assert m>2*max(req)
                vals={u%m for d in req for u in (d,-d)}
                assert len(vals)==2*len(req) and 0 not in vals
                for j in range(3,45):
                    if fact(j) not in req:assert fact(j)%m not in vals
                    counts['signed-period checks']+=1
def test_circles():
    # Auxiliary exhaustive small examples, including characteristic two.
    for m,q in ((2,2),(4,2),(3,3),(2,4)):
        b=tuple((i*i+2*i+1)%q for i in range(m))
        vs=tuple(product(range(q),repeat=m))
        def add(x,y):return tuple((a+c)%q for a,c in zip(x,y))
        def shift(x,k):return tuple(x[(i-k)%m] for i in range(m))
        @cache
        def form(x,y):return sum(u*v*b[(j-i)%m] for i,u in enumerate(x) for j,v in enumerate(y))%q
        for x,y,z in product(vs,repeat=3):
            assert (form(x,y)+form(add(x,y),z)-form(y,z)-form(x,add(y,z)))%q==0
            counts['cocycles']+=1
        for x,y,i in product(vs,vs,range(m)):
            assert form(shift(x,i),shift(y,i))==form(x,y)
            counts['translation tests']+=1
        zero=(0,)*m
        def mul(s,t):
            d,x,i=s;e,y,j=t
            ys=shift(y,i)
            return ((d+e+form(x,ys))%q,add(x,ys),(i+j)%m)
        def inv(s):
            d,x,i=s
            return ((-d+form(x,x))%q,shift(tuple(-a%q for a in x),-i),-i%m)
        ident=(0,zero,0);t=(0,zero,1)
        orb=[(0,tuple(int(i==j) for j in range(m)),0) for i in range(m)]
        for x in product(range(q),vs,range(m)):
            assert mul(inv(x),x)==mul(x,inv(x))==ident
            counts['two-sided inverses']+=1
        for i,u in enumerate(orb):
            assert mul(mul(t,u),inv(t))==orb[(i+1)%m]
            for j,v in enumerate(orb):
                assert mul(mul(mul(u,v),inv(u)),inv(v))==((b[(j-i)%m]-b[(i-j)%m])%q,zero,0)
                counts['commutator signs']+=1
def main():
    if not __debug__:raise SystemExit('Run without -O.')
    test_digits();test_stage_windows();test_late_quotient();test_distances();test_circles()
    for k,n in sorted(counts.items()):print(f'{k}: {n}')
    print('PASS')
if __name__=='__main__':main()
