"""Small numerical certificates in the paper, with no third-party imports."""
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path
import re


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def altered(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError("altered input was accepted")


def local():
    for n in (5,6,7,8):
        for x,y,z in product(range(n//2+1),repeat=3):
            if 2*(x+y)>n+z:
                continue
            diff = 2*n*(x+y)+2*z*z-12*x*y-x*x-y*y
            check(diff == 2*(x+y)*(n+z-2*(x+y))+2*(x-y)**2+(x-z)**2+(y-z)**2,
                  "square identity")
            if n==5:
                check(4*x*y<=x*x+y*y+x+y, "size five")
            if n==6:
                slack = 2*(x+y)-x%2-y%2-2*x*y
                check(slack>=0 and (slack or x%2==y%2), "size six")
                if (x,y)!=(2,2):
                    check(4*x*y<=3*(x+y), "two extra edges")
            if n==7:
                for w,v in (((0,1,4,5),3),((0,3,4,3),5)):
                    check(2*x*y<=w[x]+w[y]+v*(z==3), "size seven")
            if n==8:
                check(4*x*y<=5*(x+y)-3*(x==4)-3*(y==4)+6*(z==4), "size eight")
    for n,factors in [(9,[5,7,13]),(15,[7,7,43]),(33,[5,7,13,17,97,193])]:
        h=3*(n-1)
        check(gcd(2**h-1,3**h-1)==prod(factors), "rigidity")
        check(all(a>1 and all(a%i for i in range(2,a)) for a in factors), "prime factors")
    check([pow(2,j,193) for j in (96,48,32)]==[1,192,108] and pow(5,96,193)==192,
          "powers at 193")
    H={pow(2,j,193) for j in range(96)}
    check(len(H)==96 and H.isdisjoint({(5*x)%193 for x in H}), "final orbit")
    print("Local inequalities and rigidity arithmetic passed.")


def free(X,p=None):
    return all(((a+b-2*c)%p if p else a+b-2*c) for a,b in combinations(X,2) for c in X)


def small(X,n,k,p):
    X={x%p for x in X}
    return len(X)==n and free(X,p) and len({(2*a-b)%p for a in X for b in X})<k


def supports():
    check(2**20-1==3*5**2*11*31*41,"five-point primes")
    for p,options in ((31,((1,3),(1,5))), (41,((1,),))):
        def H(x):
            return {(sgn*x*2**j)%p for sgn in (1,-1) for j in range(10)}
        remaining=set(range(1,p))-H(1)
        choices={frozenset(H(1))} | {frozenset(H(1)|H(x)) for x in remaining}
        check({D for D in choices if len(D)==20}==
              {frozenset().union(*(H(v) for v in row)) for row in options}, "orbit list")
        for row in options:
            D=set().union(*(H(v) for v in row))
            check(len(D)==20 and {(2*x)%p for x in D}==D and 1 in D,"doubling")
            room=[x for x in sorted(D) if (x-1)%p in D and free({0,1,x},p)]
            triples=list(combinations(room,3))
            check(not any(small([0,1,*xyz],5,16,p) for xyz in triples),"Sidon control")
            print("Sidon",p,row,room,len(triples))


# Inputs (constant terms, offsets added to the variable), then exceptions
# in the first k output forms, counted from 1 in slope-first order.
ROWS={
    'a4': ((0,1,3),(0,),()),
    'b4': ((0,1),(0,2),()),
    'a5': ((0,1,3,4),(0,),()),
    'b5': ((0,1,3,-2),(0,),()),
    'c5': ((0,1,3),(0,1),()),
    'd5': ((0,1,3),(0,2),()),
    'a6': ((0,1,3,4),(0,2),(7,9,17,19)),
    'b6': ((0,1,3,-2),(0,1),()),
    'c6': ((0,1,3),(0,1,3),()),
    'd6': ((0,1,3),(0,2,3),(9,17)),
}

LOW={'a4':[(11,4),(11,9),(13,9)],'b4':[(11,5),(13,4),(13,8)],'d6':[(19,12)]}


def forms(row):
    C,T,skip=ROWS[row]
    L=[(c,0) for c in C]+[(b,1) for b in T]
    k={4:12,5:16,6:19}[len(L)]
    F=sorted({(2*x-y,2*u-v) for x,u in L for y,v in L},key=lambda l:(l[1],l[0]))
    V=[f for i,f in enumerate(F,1) if i not in skip][:k]
    return L,F,V,k


def certify(L,V,k):
    check(len(set(V))==k, "too few outputs")
    good=0
    for (a,b),(c,d) in combinations(V,2):
        A,B=a-c,b-d
        if not B:
            check(0<abs(A)<23,"parallel")
            continue
        check(abs(B)<23,"slope")
        X={B*j-A*i for j,i in L}
        if len(X)!=len(L) or not free(X):
            continue
        Y={2*x-y for x in X for y in X}
        # Count in every translate of the inclusive integer window [0,22].
        check(max(sum(y in Y for y in range(z,z+23)) for z in Y)>=k,"window")
        good+=1
    return good


def rows():
    directory=Path(__file__).resolve().parent
    formal=directory.parent/'formal'
    if not (formal/'ShortWindows.lean').is_file():
        formal=directory
    definitions={}
    for name in ('ShortWindows','SixWindows'):
        lines=(formal/(name+'.lean')).read_text(encoding='utf-8').splitlines()
        for line in lines:
            m=re.fullmatch(r'def (v?[a-d][4-6]) : Finset Line := (\{.*\})',line)
            if m:
                definitions[m[1]]=[(int(a),int(b)) for a,b in re.findall(r'\((-?\d+),(-?\d+)\)',m[2])]
    check(set(definitions)==set(ROWS)|{'v'+r for r in ROWS},"row names")
    sizes=[(15,7),(15,6),(22,10),(23,11),(23,10),(23,8),(30,8),(32,9),(32,11),(32,10)]
    for name,size in zip(ROWS,sizes,strict=True):
        L,F,V,k=forms(name)
        check(L==definitions[name] and V==definitions['v'+name],name+' coefficient list')
        good=certify(L,V,k)
        check((len(F),good)==size,name+' formal outputs and surviving lifts')
        small_primes={4:(11,13,17,19),5:(17,19),6:(19,)}[len(L)]
        hits=[(p,t) for p in small_primes for t in range(p)
              if small([x+y*t for x,y in L],len(L),k,p)]
        check(hits==LOW.get(name,[]),name+' small primes')
        print(name,'all',len(F),'selected',k,'surviving lifts',good,'hits',hits)
    L,_,V,k=forms('d6')
    check({(5,0),(-2,-1)}<=set(V),"worked collision")
    Y={i-7*j for i,j in L}
    R={2*x-y for x in Y for y in Y}
    check(set(range(-9,14))-R=={-2,8,12} and len({x%19 for x in R})==18,"worked lift")
    check(len({x%23 for x in R})>20,"the interval need not be the full image")
    L,F,V,k=forms('a6')
    altered(certify,L,V[:-1],k)
    altered(certify,L,F[:k],k)
    print("Lost output and unsafe replacement both rejected.")


if __name__=='__main__':
    local()
    supports()
    rows()
