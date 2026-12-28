"""Small exact tests against the midpoint sums. No asymptotic claim from the fixtures."""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import sys
import json
sys.path.insert(0,str(Path(__file__).resolve().parent/"controls"))
import board

def draw():
    # m=1, p=5, z=0 on both classes. The one primitive residue is zero.
    E, T = (0,1), (1,2)
    A = list(product(E,T))
    n,k = len(A),len(T)
    slots = {}
    for j,i,l in product(T,E,E):
        val = {}
        for a,x in A:
            s = j*x%5
            u = Q(2*min(s,5-s),5)
            val[a,x] = (u+(a^(i,l)[a]))/2
        for v in A:
            low = sum(q<val[v] for q in val.values())
            high = sum(q<=val[v] for q in val.values())
            slots[j,i,l,v] = Q(low+high,2*n)
    by_law = {}
    for policy in ("shared","independent_positions","independent_classes"):
        cost = Q(0)
        for a,c in product(A,repeat=2):
            if a == c:
                continue
            distance = Q(0)
            for j,i,l in product(T,E,E):
                if policy=="shared":
                    x,y=slots[j,i,i,a],slots[j,i,i,c]
                elif policy=="independent_positions":
                    x,y=slots[j,i,i,a],slots[j,l,l,c]
                else:
                    x,y=slots[j,i,l,a],slots[j,i,l,c]
                distance += abs(x-y)/(k*4)
            cost += abs(distance-Q(n+1,3*n))
        by_law[policy]=str(Q(k,2*n*n)*cost)
    assert list(by_law.values())==["1/12","1/16","7/96"],by_law
    return by_law

def repeated():
    # A separate derivation by direct enumeration over ordered class and base indices.
    # A 3-cycle of equal phases under negation is *not* assumed. Multiplicity can exceed two.
    result=[]
    for z,tau,B,t in [((0,),(0,),1,2), ((1,2),(1,0),8,2),
                       ((0,0,1,2,0),(1,0,3,2,4),8,3),
                       ((0,1,2,1,2),(0,4,3,2,1),8,5)]:
        assert all(z[tau[a]] == (-x)%3 and tau[tau[a]] == a for a,x in enumerate(z))
        C=len(z)
        U=sum(z.count(x)-1 for x in z)
        k,n,d=B*t,C*t,2*t
        equal=reg=Q(0)
        for (a,x),(c,y) in product(product(range(C),range(t)),repeat=2):
            if (a,x)==(c,y):
                continue
            if x==y:
                equal+=Q(z[a]==z[c],3)
            else:
                delta=(z[a]==z[c])+(z[a]==(-z[c])%3)-(a==c)-(a==tau[c])
                assert delta in (0,1,2)
                reg+=Q(delta,3*d)
        price=Q(B*U,3*C*C)
        scale=Q(k,2*n*n)
        assert scale*equal==price/2
        assert scale*reg==price/2*(1-Q(1,t))
        assert scale*(reg+equal)==price*(1-Q(1,d))
        if U:
            assert price>scale*(reg+equal)>price/2
        result.append([U,str(price),str(scale*(reg+equal))])
    assert [x[0] for x in result]==[0,0,6,4]
    return result

def main():
    large=board.check()
    d=6
    n,k=large["symbols"],large["rows"]
    t=n//5
    center=Q(k,2*n*n)*(Q(t*(t-1)*large["mismatch"],3*d)+Q(t*large["collision"],3))
    assert center==Q(large["alias_allowance"])*(1-Q(1,d))==Q(1,15)
    residual=abs(Q(large["J"])-center)
    assert residual==Q(176,1125)<=Q(large["finite_bound"])-Q(large["alias_allowance"])
    print(json.dumps(dict(draw=draw(), board=large, center=str(center), residual=str(residual),
                         multiplicities=repeated()),sort_keys=True))

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("tests require assertions")
    main()
