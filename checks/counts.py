"""Example of equation (2). Exact row assignment for golden or rational a.
Only the final logarithms, powers and reported values use floats. This is
a demonstration of the limit, NOT an error estimate or a certificate.
Usage: python3 counts.py golden 9
       python3 counts.py 2/3 9
"""
from collections import Counter
import math
from fractions import Fraction
import sys
from crosscheck import one,zero,g,g2,mul,add,sub,beta,beta3

def floor_g(x):
    a,b=x
    # floor((2a-b+b*sqrt(5))/2) using only integer square roots.
    t=math.isqrt(5*b*b)
    return (2*a-b+(t if b>=0 else -t-1))//2

def rows(param,n):
    maps=Counter({(0,zero):1})
    if param=="golden":
        a,negative_c,one_a=g,sub(zero,mul(g,g2)),g2
        A,C=beta,beta3
    else:
        f=Fraction(param)
        if not Fraction(1,2)<f<1:
            raise ValueError("use a rational number in (1/2,1) or golden")
        a,negative_c,one_a=(f,0),(1-2*f,0),(1-f,0)
        A,C=(1/f,0),(1/(2*f-1),0)
    inv=[one]
    mid=[one]
    for _ in range(n):
        inv.append(mul(inv[-1],A))
        mid.append(mul(mid[-1],C))
    for l in range(1,n+1):
        next_maps=Counter()
        for (k,t),v in maps.items():
            left=mul(a,t)
            next_maps[k,left]+=v
            next_maps[k+1,add(a,mul(negative_c,t))]+=v
            next_maps[k,add(one_a,left)]+=v
        maps=next_maps
        r=[mul(inv[l-k],mid[k]) for k in range(l+1)]
        bins=[Counter() for k in range(l+1)]
        for (k,t),v in maps.items():
            u=mul(t,r[k])
            j=(floor_g(u) if param=="golden" else math.floor(u[0]))-(k%2)
            assert j>=0
            bins[k][j]+=v
        for k,b in enumerate(bins):
            assert sum(b.values())==math.comb(l,k)*2**(l-k)
        yield bins,len(maps)

def demo(param,n):
    if n<1:
        raise ValueError("n must be a positive integer")
    print("a =",param)
    print("n   distinct maps   occupied rows      D_n")
    for l,(bins,card) in enumerate(rows(param,n),1):
        X=l*math.log(3)
        best=1.0
        for k,b in enumerate(bins):
            if param=="golden":
                Y=(l+2*k)*math.log((1+math.sqrt(5))/2)
            else:
                a=Fraction(param)
                Y=-(l-k)*math.log(float(a))-k*math.log(float(2*a-1))
            if Y<X:
                best=max(best,math.log(math.fsum(v**(Y/X) for v in b.values()))/Y)
        print(f"{l:2}  {card:12}  {sum(map(len,bins)):14}    {best:12.9f}")

if __name__=="__main__":
    demo(sys.argv[1] if len(sys.argv)>1 else "golden",
         int(sys.argv[2]) if len(sys.argv)>2 else 9)
