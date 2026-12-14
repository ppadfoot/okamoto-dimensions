"""Independent check of the seven-state recursion against the original signed IFS.
Run with Python 3.9+ without -O. Endpoint arithmetic is exact in Z[g].
CDF values use Q[g]. The test includes all seven measures at all 6765 cells.
"""
from functools import lru_cache
from fractions import Fraction as F
import certificate as cert

# A pair (a,b) represents a+b*g with g^2=1-g. Integer pairs suffice
# for interval endpoints, fractional pairs for the probabilities.
def mul(x,y):
    a,b=x
    c,d=y
    return (a*c+b*d, a*d+b*c-b*d)

def add(x,y):
    return x[0]+y[0],x[1]+y[1]

def sub(x,y):
    return x[0]-y[0],x[1]-y[1]

def sign(x):
    a,b=x
    h=2*a-b
    if b<0:
        return -sign((-a,-b))
    if h>=0:
        return int(h>0 or b>0)
    return 1 if 5*b*b>h*h else -1

zero,one,g=(0,0),(1,0),(0,1)
g2=mul(g,g)
beta=(1,1)
beta2=mul(beta,beta)
beta3=mul(beta2,beta)
assert mul(beta,g)==one

def inv(x):
    a,b=x
    norm=a*a-a*b-b*b
    return F(a-b,norm),F(-b,norm)

p=mul(g,inv((-1,4)))
q=sub(one,add(p,p))
F2=mul(p,inv(add(one,p)))
F1=sub(one,F2)
active=set()

@lru_cache(None)
def cdf(x):
    if sign(x)<=0:
        return zero
    if sign(sub(x,one))>=0:
        return one
    if x==g2:
        return F2
    if x==g:
        return F1
    assert x not in active,x
    active.add(x)
    left=cdf(mul(beta,x))
    # With the original negative middle slope, use a tail probability.
    middle=sub(one,cdf(mul(beta3,sub(g,x))))
    right=cdf(mul(beta,sub(x,g2)))
    value=add(mul(p,add(left,right)),mul(q,middle))
    active.remove(x)
    return value

def contained(x,interval):
    return (sign(sub(x,(F(interval.l,cert.S),0)))>=0 and
            sign(sub((F(interval.h,cert.S),0),x))>=0)

def ends(n):
    if n<=0:
        yield zero,one
    else:
        for l,r in ends(n-1):
            yield mul(g,l),mul(g,r)
        for l,r in ends(n-2):
            yield add(g,mul(g2,l)),add(g,mul(g2,r))

def check():
    forms=((zero,one),((-1,-1),beta2),((0,-1),one),(g,one),
           (zero,beta2),(g2,one),(zero,beta))
    prev=zero
    n=0
    for (l,r),(X,L) in zip(ends(18),cert.parts(18)):
        assert prev==l and sign(sub(r,l))>0 and contained(sub(r,l),L)
        prev=r
        for (d,h),xr in zip(forms,X):
            mass=sub(cdf(add(d,mul(h,r))),cdf(add(d,mul(h,l))))
            assert contained(mass,xr),(l,r,d,h)
        n+=1
    assert prev==one and n==6765
    print("Signed-branch CDF agrees on all",7*n,"masses and",n,"lengths.")
    print("Exact CDF endpoint evaluations:",cdf.cache_info().currsize)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
