"""Independent finite checks of the golden slice and the two additional laws.
Uses Q(g) and outward integer interval arithmetic. Run with Python 3.9+ without -O.
"""
from fractions import Fraction as F
from functools import cmp_to_key
from collections import Counter
import crosscheck as x
import certificate as c
import measure_bounds as mb
from crosscheck import add, sub, mul, sign, zero, one, g, g2, inv

def check_basis(p):
    # Compare row multiplication with each column of the signed-law recursion.
    # B is the label of the right cell. Entries below are exact rationals.
    q=1-2*p
    unit=[[int(i==j) for j in range(7)] for i in range(7)]
    for right in [False,True]:
        rows=[mb.apply([c.box(t) for t in row],right) for row in unit]
        for j,(a,b,d,e,f,h,k) in enumerate(unit):
            col=((p*p*(e+a)+p*q*f,a,p*(p*a+q*b+p*d),0,0,0,0) if right
                 else (p*a+q*b+p*d,0,0,p*h,k,p*e+q*f+p*a,a))
            for i,v in enumerate(col):
                assert x.contained((v,0),rows[i][j])
    print("Both terminal-state updates agree on all 98 basis entries.")

def check_distribution(p):
    x.p=(p,0)
    x.q=(1-2*p,0)
    x.F2=mul(x.p,inv(add(one,x.p)))
    x.F1=sub(one,x.F2)
    x.cdf.cache_clear()
    c.p=c.box(p.numerator)/p.denominator
    c.q=1-2*c.p
    m=c.p/(1+c.p)
    c.M=(c.box(1),c.box(1),m,m,c.box(1),1/(1+c.p),c.box(1))
    print("Checking outer probability",p)
    x.check()
    check_basis(p)

def audit_depths(limit=11):
    intervals=Counter({(zero,one):1})
    mid=[]
    print("n   m_n(1/2)   m_n(g^2)   L_n")
    for n in range(limit+1):
        assert sum(intervals.values())==3**n
        center=boundary=0
        starts,ends=Counter(),Counter()
        for (l,r),v in intervals.items():
            assert sign(sub(r,l))>0
            if sign(sub(add(l,l),one))<=0<=sign(sub(add(r,r),one)):
                center+=v
            if sign(sub(l,g2))<=0<=sign(sub(r,g2)):
                boundary+=v
            starts[l]+=v
            ends[r]+=v
        current=peak=0
        for y in sorted(starts.keys()|ends.keys(),key=cmp_to_key(lambda s,t:sign(sub(s,t)))):
            current+=starts[y]
            peak=max(peak,current)
            current-=ends[y]
        assert current==0
        mid.append(center)
        assert center==([1,3,5][n] if n<3 else mid[n-1]+2*mid[n-3])
        assert boundary==1+2*n
        print(n,center,boundary,peak)
        if n==limit:
            return
        nxt=Counter()
        for (l,r),v in intervals.items():
            nxt[mul(g,l),mul(g,r)]+=v
            nxt[add(g2,mul(g,l)),add(g2,mul(g,r))]+=v
            nxt[sub(g,mul(mul(g,g2),r)),sub(g,mul(mul(g,g2),l))]+=v
        intervals=nxt

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    audit_depths()
    check_distribution(F(1,3))
    check_distribution(F(53,125))
