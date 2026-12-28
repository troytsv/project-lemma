"""Small-board and exact-budget regressions. No empirical step is a proof input."""
from pathlib import Path
from math import isqrt, gcd, comb
from fractions import Fraction as F
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from assist import labeltest

def price(k,n,t,w):
    return F(160*k*n*w*w+6*n*n*t*w,n**3)

def compare(m,D,delta):
    b=sum(gcd(i,j,m)==1 for i in range(m) for j in range(m))
    C=m*m+D
    q=2*C
    gap=F(b,C)*(1+F(1,2*C))
    assert q*gap<=q-1
    if C==b+1:
        assert C*gap>C-1
    a=262144*q*q
    K=C*8*(isqrt(C-1)+1)**3
    N=15*C
    A=5+K*(K+32*N)+32*N
    pad=C*(3+32*N)
    disp=F(C*A+C-1,2)
    if (m,D)==(2,0):
        assert (b,C,pad,disp)==(3,4,7692,F(2235927,2))
    assert disp>pad # failed replacement on these instances
    u=max(C,64*a,int(512*a/delta)+1,int(disp)+1)
    for n in ((u-1)**4+1,u**4,u**4+1):
        s=1+isqrt(isqrt(n-1))
        assert (s-1)**4<n<=s**4<=16*n
        if n!=s**4:assert isqrt(isqrt(n))**4<n
        assert n.bit_length()<=6*s-1 and n>4*a*s
        t=s*s
        k=(b*n)//C
        assert k<=n<=t*t and disp<=s
        assert 512*a<=s*delta
        bound=F(2560*a*a,s*s)+F(96*a,s)
        assert price(k,n,t,a*s)<=bound<=delta/3
        assert F(k*n*C*C,2)+2*disp*t*comb(n,2)<=4*n*n*t*a*s<=delta*n**3/3
        if n==u**4:
            assert 4*a*u*u<=n
            assert price(k,n,t,a*u*u)>=6
            # Deleting the linear 96a/s term is already false in the same regime.
            assert price(k,n,t,a*s)>F(2560*a*a,s*s)
    print(f'PASS price m={m} D={D} B={b} C={C} q={q} delta={delta} u={u}')

if __name__=='__main__':
    assert __debug__ and sys.flags.isolated
    assert sorted(labeltest.T+tuple(-x%labeltest.P for x in labeltest.T))==list(labeltest.STAR)
    for S in [(),((0,0),),labeltest.PHASES]:labeltest.check_copies(S)
    for m,D,delta in [(2,0,F(1)),(2,1,F(1,2)),(2,4,F(1,5)),(6,0,F(1,19)),(6,36,F(1,200))]:
        compare(m,D,delta)
    print('Finite controls only. The rank examples are below cutoff. Budget sizes are not field witnesses.')
