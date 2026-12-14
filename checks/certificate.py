"""Okamoto graph, golden parameter. Python 3.9+, standard library only.
Run with python3 certificate.py. All comparisons use exact integers.
The interval class encloses real values on a 10^(-32) grid.
"""
from math import isqrt

S = 10**32

def up(a, b):
    return -((-a)//b)

class Box:
    __slots__ = ("l", "h")
    def __init__(self,l,h):
        assert l<=h
        self.l,self.h=l,h
    def __add__(x,y):
        y=box(y)
        return Box(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __neg__(x):
        return Box(-x.h,-x.l)
    def __sub__(x,y):
        return x+-box(y)
    def __rsub__(x,y):
        return box(y)+(-x)
    def __mul__(x,y):
        y=box(y)
        if x.l>=0 and y.l>=0:
            return Box(x.l*y.l//S,up(x.h*y.h,S))
        z=x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h
        return Box(min(z)//S,up(max(z),S))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=box(y)
        assert y.l>0
        return x*Box(S*S//y.h,up(S*S,y.l))
    def __rtruediv__(x,y):
        return box(y)/x
    def root(x):
        assert x.l>=0
        return Box(isqrt(x.l*S),isqrt(x.h*S)+1)
    def show(x):
        # Decimal enclosure to 10 places for positive intervals
        assert x.l>=0
        D=10**10
        def fmt(i):
            return str(i//D)+"."+str(i%D).zfill(10)
        return "["+fmt(x.l*D//S)+", "+fmt(up(x.h*D,S))+"]"

def box(x):
    return x if isinstance(x,Box) else Box(x*S,x*S)

def small_log(x):
    # 2 atanh(z), truncation after z^47. For z<=0.34 the
    # remainder is bounded above by 2*z^49/(1-z^2).
    z=(x-1)/(x+1)
    assert 0<=z.l and 100*z.h<=34*S
    w=z*z
    t=z
    v=box(0)
    for k in range(1,48,2):
        v=v+t/k
        t=t*w
    return 2*v+Box(0,(2*t/(1-w)).h)

ln2=small_log(box(2))

def log(x):
    x=box(x)
    assert x.l>0
    k=x.l.bit_length()-S.bit_length()
    if k>=0:
        y=x/(2**k)
    else:
        y=x*(2**(-k))
    if y.l<S:
        y=2*y
        k-=1
    return small_log(y)+ln2*k

g=(box(5).root()-1)/2
Z=4*g-1
p=g/Z
q=1-2*p
M=(box(1),box(1),p/(1+p),p/(1+p),box(1),1/(1+p),box(1))
O=box(0)

def A(X):
    a,b,c,d,e,f,h=X
    return (p*a+q*b+p*c,O,O,p*f,h,p*d+q*e+p*a,a)

def B(X):
    a,b,c,d,e,f,h=X
    return (p*p*(d+a)+p*q*e,a,p*(p*a+q*b+p*c),O,O,O,O)

def parts(n):
    if n<=0:
        yield M,box(1)
    else:
        for X,L in parts(n-1):
            yield A(X),g*L
        for X,L in parts(n-2):
            yield B(X),g*g*L

def check():
    T=A(B(B(B(B(M)))))
    r=box(1)
    for _ in range(9):
        r=r*g
    b=max((x/m/r).h for x,m in zip(T,M))
    print("Maximum relative mass of ABBBB below",Box(b,b).show())
    assert 4*b<3*S
    u=(56472,327,20359,15360,0,7482,0)
    assert sum(u)==100000
    sums=[O]*7
    checkmass=[O]*7
    length=O
    E=O
    count=0
    for X,L in parts(18):
        count+=1
        length=length+L
        Y=[x/m for x,m in zip(X,M)]
        R=sum(w*y for w,y in zip(u,Y))/100000
        weight=(L/R).root()
        for i in range(7):
            sums[i]=sums[i]+Y[i]*weight
            checkmass[i]=checkmass[i]+Y[i]
        # Joint masses on the cell A followed by this stopping word
        t=(p*X[0],q*X[1],p*X[2])
        for v in t:
            if v.h:
                assert v.l>0
                # A single nonzero entry contributes exactly zero.
                if sum(u.h>0 for u in t)>1:
                    E=E+v*log(sum(t)/v)
    assert count==6765
    assert all(v.l<=S<=v.h for v in checkmass+[length])
    print("Number of stopping words",count)
    for i,x in enumerate(sums):
        print("C%d"%i,x.show())
        assert x.h*1000<962*S
    L=-log(g)
    ln3=log(3)
    hp=-2*p*log(p)-q*log(q)
    chi=(1+2*q)*L
    lower=(hp-E)/chi+E/ln3
    dbox=1+log(Z)/ln3
    theta=box(61)/100
    assert (L/ln3).l>(1-theta).h
    assert 2*L.l>ln2.h
    t0=(theta*ln3/L-1)/2
    upper1=1-theta+(log(box(5)/2)+t0*ln2)/ln3
    upper2=dbox+2*(1-theta)*log(box(962)/1000)/(19*L)
    natural=2-5*L/(3*ln3)
    assert natural.h*1000<1270*S
    print("Natural measure upper bound",natural.show())
    for k,v in [('E',E),('H',hp),('chi',chi),('Dbox',dbox),('lower',lower),
                ('upper via types',upper1),('upper via affinity',upper2)]:
        print(k,v.show())
    assert lower.l*100000>134257*S
    assert max(upper1.h,upper2.h)*10000<13487*S
    assert 13520*S<dbox.l*10000 and dbox.h*1000000<1352003*S
    print("Certified 1.34257 < dim_H < 1.3487 < 1.3520 < dim_box.")
if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that interval assertions are checked.")
    check()
