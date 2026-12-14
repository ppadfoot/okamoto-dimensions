"""Outward enclosures of information for the golden parameter.
Python 3.9+, run without -O. All probabilities use integer intervals.
"""
import certificate as c
from certificate import box, log, S, g, O

def entropy(t):
    nz=[x for x in t if x.h]
    if len(nz)<=1:
        return O
    total=sum(nz)
    return sum(v*log(total/v) for v in nz)

def apply(row,B):
    a,b,d,e,f,h,j=row
    p,q=c.p,c.q
    if B:
        return (a*p*p+b+d*p*p, d*p*q,d*p*p,a*p*p,a*p*q,O,O)
    return (p*(a+h)+j,q*a,p*a,p*h,q*h,p*e,f)

def leaves(n,rows):
    if n<=0:
        yield rows
    else:
        for B in (False,True):
            yield from leaves(n-1-int(B),[apply(row,B) for row in rows])

def bounds(p,n):
    c.p=p
    c.q=q=1-2*p
    m=(box(1),box(1),p/(1+p),p/(1+p),box(1),1/(1+p),box(1))
    w=(p,q,p)
    rows=[[v if l==i else O for l in range(7)] for i,v in enumerate(w)]
    below=above=O
    # In the right cell only symbol 2 occurs.
    totals=[O,O,O]  # added separately below
    count=0
    for R in leaves(n,rows):
        count+=1
        T=[[v*x for v,x in zip(row,m)] for row in R]
        t=[sum(row) for row in T]
        totals=[u+v for u,v in zip(totals,t)]
        above+=entropy(t)
        for col in zip(*T):
            below+=entropy(col)
    totals[2]+=p*(1-m[2])
    for u,v in zip(totals,w):
        assert u.l<=v.h and v.l<=u.h
    H=entropy(w)
    Y=-(1+2*q)*log(g)
    X=log(3)
    assert X.l>Y.h
    info=c.Box((H-above).l,(H-below).h)
    dim=H/X+(1/Y-1/X)*info
    vertical=info/Y
    print('p',p.show(),'stops',count)
    for name,val in [('E minus',below),('E plus',above),('information',info),
                     ('vertical dimension',vertical),('graph measure dimension',dim)]:
        print(name,val.show())
    return vertical,dim

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    v,d=bounds(box(1)/3,18)
    assert v.l*10**7>9288099*S and v.h*10**7<9288114*S
    assert d.l*10**7>12507510*S and d.h*10**7<12507514*S
    b,r=bounds(box(424)/1000,18)
    assert r.l*10**6>1342796*S
