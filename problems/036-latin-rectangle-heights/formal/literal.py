"""Independent physical checks for the short-range bound. Standard library, no Lean calls."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def problem(k,n):
    return 2 <= k and 4*k+2 <= n and k**3 <= n*n

def latin(A):
    n=len(A[0])
    return (all(sorted(r)==list(range(n)) for r in A)
            and all(len(set(c))==len(A) for c in zip(*A)))

def score(A):
    """Three times the original unordered score, using displayed rows only."""
    k,n=len(A),len(A[0])
    return sum(abs(3*sum(abs(row.index(x)-row.index(y)) for row in A)-k*(n+1))
               for x,y in combinations(range(n),2))

def invert(A):
    return [list(map(row.index,range(len(row)))) for row in A]

def sample(n,a,b,pattern):
    assert problem(a+b,n)
    D=lcm(a,b)
    A=[]; T=[]
    for m in (a,b):
        assert 1 <= m and sum(Q(1,d) for d in range(1,m+1) if not m%d)<=4
        V=[d for d in range(m) if gcd(d,m)==1]
        v=[V[(7*y+3)%len(V)] for y in range(n)]
        if pattern=="even": u=[y%m for y in range(n)]
        elif pattern=="six": u=[int(y>=6)%m for y in range(n)]
        elif pattern=="flat": u=[0]*n
        else: u=[(5*y*y+11*y+3)%m for y in range(n)]
        W=[*range(0,m,2),*reversed(range(1,m,2))]
        ranks=[[W[(u[y]+j*v[y])%m] for y in range(n)] for j in range(m)]
        assert all(sorted(col)==list(range(m)) for col in zip(*ranks))
        for r in ranks:
            row=sorted(range(n),key=lambda x:(r[x],x))
            A.append(row)
            T.append([n*y*(D//m) for y in r])
            assert all(row.index(x)==sum(r[y]<r[x]+(y<x) for y in range(n)) for x in range(n))
    return A,T,D

def jumps(k,n):
    family={}
    for d,odd in product(range(1,k+1),[False,True]):
        image=list(range(n))
        for p in range(n-d):
            if (p//d)%2==odd:
                image[p],image[p+d]=image[p+d],image[p]
        assert all(image[image[p]]==p and abs(image[p]-p)<=k for p in range(n))
        family[d,odd]=image
    for p in range(k,n-k):
        assert sorted(s[p]-p for s in family.values())==[*range(-k,0),*range(1,k+1)]
    return family

def orientation():
    A=[list(map(int,"0246897531")),list(map(int,"1357986420"))]
    assert latin(A) and score(A)==504 and score(invert(A))==480
    print("display 2x10",score(A),"mistaking positions for entries",score(invert(A)))
    a=list(range(14)); b=[0,*range(2,14),1]; c=[*range(2,14),1,0]
    for t,crow in enumerate((c,[*range(3,14),0,1,2])):
        A=[a,b,crow]
        assert not latin(A)
        for r in (0,1):
            B=[p.copy() for p in A]
            B[r][0],B[r][1]=B[r][1],B[r][0]
            assert latin(B[:2]) and latin(B)==(r==0 or t==1)
            if not latin(B): assert B[1][0]==B[2][0]==2
            print("traded",t,r,"latin",latin(B),"3I",score(B))
    assert not problem(17,70) and 17**3-70**2==13 and problem(17,71)
    assert problem(25,125) and not problem(25,124)
    assert not problem(2,9) and problem(2,10)
    for m,u,v,expect in [(1,0,0,0),(4,1,0,12),(6,1,2,38)]:
        total=sum(t*(m-t) for t in ((u+j*v)%m for j in range(m)))
        assert total==expect
        d=gcd(v,m); r=u%d
        assert total==m*(Q(m*m-d*d,6)+r*(d-r))
        if m==6: assert total!=m*Q(m*m-d*d,6)==32
    print("arc and boundaries passed")

def collisions(A):
    return {(x,i,j) for col in zip(*A) for i,j in combinations(range(len(A)),2)
            if col[i]==col[j] for x in (col[i],)}

def local_choices(A,i,x,y):
    p=A[i].index(x); q=A[i].index(y)
    return (all(r[q]!=x for r in A),all(r[p]!=y for r in A))

def repair(A,marks,small):
    A=[r.copy() for r in A]
    k,n=len(A),len(A[0])
    if small:
        old=score(A); clashes=collisions(A)
    for i,x in sorted(marks):
        p=A[i].index(x)
        # Deliberately repair every mark, including those no longer necessary.
        sign=1 if p+2*k<n else -1
        q=next(q for q in range(p,p+sign*(2*k+1),sign)
               if all(local_choices(A,i,x,A[i][q])))
        A[i][p],A[i][q]=A[i][q],A[i][p]
        assert 0<abs(p-q)<=2*k
        if small:
            now=score(A); remaining=collisions(A)
            assert now-old<=12*k*n and remaining<=clashes
            assert not any(x==y and i in {u,v} for y,u,v in remaining)
            clashes=remaining; old=now
    assert latin(A)
    return A

def check(a,b,n,tag,exhaust):
    k=a+b
    A,T,D=sample(n,a,b,tag)
    P=invert(A)
    F=jumps(k,n)
    if a==b==1: assert A[0]==A[1] and not latin(A)
    U=[[abs(p*D-t) for p,t in zip(r,s)] for r,s in zip(P,T)]
    rivals={}
    for i,x in product(range(k),range(n)):
        h=2*k*D+2*U[i][x]
        S={j for j in range(k) if abs(T[j][x]-T[i][x])<=h}
        assert len(S)*n*D<=2*n*D+2*h*k
        rivals[i,x]=S-{i}
    edge={(i,x) for i,x in rivals if not k<=P[i][x]<n-k}
    assert len(edge)==2*k*k
    price=[]; repaired=[]; costs=Counter()
    opts=product(F,repeat=k) if exhaust else [tuple((i%k+1,i%2==1) for i in range(k))]
    for omega in opts:
        B=[[r[q] for q in F[m]] for r,m in zip(A,omega)]
        Qpos=invert(B)
        hits={(i,x) for (i,x),S in rivals.items() if any(Qpos[i][x]==Qpos[j][x] for j in S)}
        marks=edge|hits
        if exhaust:
            for x,i,j in collisions(B):
                assert abs(P[i][x]-P[j][x])<=2*k
                assert (i,x) in marks or (j,x) in marks
        if tag=="six" and all(o==(3,False) for o in omega):
            assert A[:2]==[list(range(n))]*2 and A[2]==[*range(6,n),*range(6)]
            assert Qpos[0][1]==4 and Qpos[0][9]==6 and Qpos[0][7]==10
            assert [(y,local_choices(B,0,1,y)) for y in (7,9,2)]==[
                (7,(True,False)),(9,(False,True)),(2,(True,True))]
            assert Qpos[0][4]==Qpos[1][4]==1 and U[0][4]==U[1][4]
            assert {(0,4),(1,4)}<=hits and not {(0,4),(1,4)}&edge
        fixed=repair(B,marks,exhaust)
        s=score(B); r=score(fixed)
        assert r<=s+12*k*n*len(marks)
        price.append(s+12*k*n*len(marks)); repaired.append(r)
        costs.update(outcomes=1,marks=len(marks),moved3I=s)
    if exhaust:
        assert costs['outcomes']==(2*k)**k
        assert Q(costs['moved3I'],len(price))<=score(A)+30*n**3
        assert Q(costs['marks'],len(price))<=n+4*k*k+Q(2*sum(map(sum,U)),n*D)
    print("trial",k,n,tag,dict(costs),"3I raw",score(A),"repaired min/max/sum",
          min(repaired),max(repaired),sum(repaired),"price sum",sum(price))

if __name__=="__main__":
    print("literal",sha256(Path(__file__).read_bytes()).hexdigest())
    orientation()
    check(1,1,10,'flat',True)
    for tag in ('even','six','flat'): check(1,2,14,tag,True)
    check(2,4,26,'mix',False)
    check(7,10,71,'mix',False)
    check(12,13,125,'mix',False)
    print('PASS literal arrays, complete small shakes at fixed paths, selected larger arrays')
