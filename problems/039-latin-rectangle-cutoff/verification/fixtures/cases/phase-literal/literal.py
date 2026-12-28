"""Independent finite score checks. All distances use integer numerators."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd
from hashlib import sha256
import json

def beta6(i,m): # numerator for 6 m^2 beta(i/m)
    i %= m
    return 6*i*i - 6*m*i + m*m

def score(i,s,m,p):
    t = (i*p+s*m)%(m*p)
    return 2*min(t,m*p-t)

def kernel6(i,j,m):
    # use polynomial moments of literal origin distances, not Fourier modes
    a,b = score(i,0,m,1),score(j,0,m,1)
    ell6 = lambda a: 6*a*a - 6*a*m + 3*m*m
    return ell6(a) + ell6(b) - 2*m*m - 6*m*abs(a-b)

def inverse_count(m):
    return sum(gcd(gcd(x,y),m)==1 for x,y in product(range(m),repeat=2))

def distribution(m):
    H = list(product(range(m),repeat=2))
    L = [(x,y) for x,y in H if gcd(x,y,m)==1]
    B=len(L)
    q=m
    rhs=m*m
    for i in range(2,m+1):
        if q%i==0:
            rhs = rhs//(i*i)*(i*i-1)
            while q%i==0:
                q//=i
    assert B==rhs and B>0
    phases=lambda a:[(a[0]*x+a[1]*y)%m for x,y in L]
    table={a:phases(a) for a in H}
    for a,vec in table.items():
        assert sum(beta6(t,m) for t in vec)==m*m*B*(a==(0,0))
        assert sum(beta6(a[0]*x+a[1]*y,m) for x,y in H)==m*m*gcd(*a,m)**2
    if m==6:
        assert [Counter(x for x,y in L)[i] for i in range(m)]==[2,6,3,4,3,6]
        report=[sum(beta6(2*x,m) for x,y in A) for A in [L,H]]
        assert report==[0,144]
        print("m=6 nonunit all vs primitive",report[::-1],"denominator",6*m*m)
    return H,L,table

def test_lines(m,p):
    assert p>=5 and all(p%i for i in range(2,p))
    d=p-1
    rows=[[score(i,s,m,p) for s in range(p)] for i in range(m)]
    coeff={}
    for i,j in product(range(m),repeat=2):
        D=[[abs(a-b) for b in rows[j]] for a in rows[i]]
        independent=sum(sum(row[1:]) for row in D[1:])
        K,Kp=kernel6(i,j,m),kernel6(p*i,p*j,m)
        assert K==2*(beta6(i-j,m)+beta6(i+j,m))
        for r in range(1,p):
            line=sum(D[s][s*r%p] for s in range(1,p))
            diff=d*line-independent
            exact=p*p*K-Kp
            if r in (1,p-1):
                x=i-j if r==1 else i+j
                exact+=2*d*(beta6(p*x,m)-p*p*beta6(x,m))
            assert 6*m*diff==exact,(m,p,i,j,r,6*m*diff,exact)
            if r not in (1,p-1):
                assert abs(Q(diff,m*p)-Q(d*K,6*m*m))<=1
            coeff[i,j,r]=diff
    return coeff

def actual(m,p,table,coeff):
    # Use all genuine rows in L x T; check a nontrivial choice of signs.
    T=[i if i%2 else p-i for i in range(1,p//2+1)]
    assert set(T).isdisjoint({p-x for x in T})
    assert set(T+[p-i for i in T])==set(range(1,p))
    B=len(table[0,0])
    C=m*m
    d=p-1
    n=C*len(T)
    k=B*len(T)
    counter=Counter()
    digest=sha256()
    dist={(a,x): [score(i,x*j,m,p) for i in vec for j in T] for a,vec in table.items() for x in T}
    full={(i,j):sum(abs(score(i,s,m,p)-score(j,t,m,p))
                   for s in range(1,p) for t in range(1,p)) for i,j in product(range(m),repeat=2)}
    for a,A in table.items():
        for b,D in table.items():
            eq=int(a==b)
            opp=int(all((v+w)%m==0 for v,w in zip(a,b)))
            eqp=int(all(p*(v-w)%m==0 for v,w in zip(a,b)))
            oppp=int(all(p*(v+w)%m==0 for v,w in zip(a,b)))
            K=Q(eq+opp,3)
            assert Q(sum(kernel6(i,j,m) for i,j in zip(A,D)),6*m*m*B)==K
            Pi=Q(eq+opp,2)-Q(1,C)
            assert Q(1,3)+K/d-2*Pi/(3*d)==Q(n+1,3*n)
            cross=Q(sum(full[i,j] for i,j in zip(A,D)),B*d*d*m*p)
            for x,y in product(T,repeat=2):
                r=y*pow(x,-1,p)%p
                assert r!=p-1 and ((x==y)==(r==1))
                raw=sum(abs(a0-b0) for a0,b0 in zip(dist[a,x],dist[b,y]))
                delta=Q(raw,k*m*p)-cross
                assert delta*d*d==Q(sum(coeff[i,j,r] for i,j in zip(A,D)),B*m*p)
                expected=p*K-Q(eqp+oppp,3*p)
                if r==1:
                    expected+=d*(Q(eqp,3*p)-p*Q(eq,3))
                assert delta*d*d==expected,(m,p,a,b,x,y,delta,expected)
                if (a,x)!=(b,y) and gcd(m,p)==1:
                    assert delta==Q(p+1,p*d)*K
                digest.update(f"{raw}\n".encode())
                counter['labels']+=1
                counter['same_base']+=x==y and a!=b
                counter['self_opp']+=eq*opp*(x!=y)
                counter['omitted_diagonal']+=(a,x)==(b,y)
    assert counter['labels']==n*n and counter['omitted_diagonal']==n
    return dict(m=m,p=p,B=B,C=C,n=n,k=k,T=T,counts=dict(counter),rows_sha=digest.hexdigest())

def main():
    checks=[]
    lines=0
    for m in [1,2,3,4,5,6,7,8,9,10,12,18,25]:
        H,L,table=distribution(m)
        for p in [5,7,11]:
            coeff=test_lines(m,p)
            lines+=len(coeff)
            if (m,p) in [(1,5),(2,5),(4,7),(5,5),(6,5),(6,7),(9,5)]:
                checks.append(actual(m,p,table,coeff))
    print(json.dumps(checks,sort_keys=True))
    print("exact folded distances incl both exceptional ratios",lines,
          "literal ordered physical label pairs",sum(row["counts"]['labels'] for row in checks))
    # An opposite-pair set containing both signs admits r=-1.
    assert 4*pow(1,-1,5)%5==4
    # m=2, a=a'=-a. Omitting one indicator spoils centering at p=5.
    wrong=Q(1,3)+Q(1,12)-2*(1-Q(1,4))/12
    assert wrong==Q(7,24) and wrong!=Q(9,24)
    # A nontrivial finite residual persists under raw scores.
    assert Q(5+1,5*4)*Q(2,3)-Q(2,3*4)==Q(1,30)
    print("double count needed",wrong,"vs",Q(9,24),"raw residual",Q(1,30))

if __name__=="__main__":
    main()
