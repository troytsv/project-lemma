"""Literal abelian groups. Independent of the Lean development and its indexes."""
from itertools import product, combinations, permutations
from collections import defaultdict
from sys import argv


def require(ok, why):
    if not ok:
        raise ValueError(why)


class Law:
    def __init__(self, *orders):
        self.orders=orders

    def plus(self,x,y):
        return tuple((a+b)%m if m else (a+b) for m,a,b in zip(self.orders,x,y,strict=True))

    def free(self,A):
        # The requested condition also tests x=z with y different.
        doubles=defaultdict(set)
        for y in A:doubles[self.plus(y,y)].add(y)
        for x,z in product(A,repeat=2):
            if any(not (x==y==z) for y in doubles.get(self.plus(x,z),())):
                return False
        return True

    def outputs(self,A,T):
        return {self.plus(x,i) for x in A for i in T}

    def all_equal(self,A,T):
        return [U for k in range(len(A)+1) for group in combinations(A,k)
                if len(self.outputs((U:=set(group)),T))==2*k]

    def square_type(self,T):
        # t,u,v,w are all distinct. The relation rules out opposite directions.
        require(len(T)==4,"square candidates")
        def triple(x):return self.plus(x,self.plus(x,x))
        found=False
        for t,u,v,w in permutations(T):
            if self.plus(u,v)==self.plus(t,w):
                found=True
                if triple(u)==triple(t)==triple(v):return "plane"
        return "other square" if found else "not square"

    def stats(self,A,T):
        require(len(T)>=4 and self.free(A) and self.free(T),"hypotheses")
        b=len(self.outputs(A,T))
        d=b-2*len(A)
        require(d>=0,"floor")
        if len(T)>=5:require(len(A)<=7*d,"many shifts")
        return len(A),b,d


def layer(A,h):
    return {(x,y,h) for x,y in A}


law=Law(3,3,0)
unit={(0,0),(0,1),(1,0),(1,1)}
good={(0,0),(0,1),(1,2),(2,2)}
T=layer(unit,0)


def height_test(S, expected, target):
    require(law.stats(S,T)==expected,"stats")
    # Verify separation and each local minimum directly on original rows.
    seen=set()
    whole=set()
    possibilities=1
    for k in {x[2] for x in S}:
        A={x for x in S if x[2]==k}
        B=law.outputs(A,T)
        require(B.isdisjoint(seen),"separation")
        seen.update(B)
        rows=[set(U) for n in range(len(A)+1) for U in combinations(A,n)]
        require(all(len(law.outputs(U,T))>=2*len(U) for U in rows),"restricted floor")
        pieces=law.all_equal(A,T)
        greatest=set().union(*pieces)
        require(greatest in pieces,"no greatest set")
        whole.update(greatest)
        possibilities*=len(pieces)
    require(seen==law.outputs(S,T) and whole==target,"literal greatest")
    require(len(law.outputs(whole,T))==2*len(whole),"joined equality")
    # Count candidate centers by testing literal coordinate neighborhoods.
    centers=set()
    for i,j,k in S:
        arms={((i+u)%3,(j+v)%3,k) for u,v in ((0,0),(1,1),(1,-1),(2,0))}
        if arms<=S:centers.update(arms)
    require(centers==whole,"whole crosses")
    return possibilities


def sharp():
    for r in [0,1,5,6,13]:
        R=set().union(*(layer(good,3**j) for j in range(r)))
        S=R | layer(unit,3**r)
        n,b,d=law.stats(S,T)
        p=height_test(S,(4*(r+1),8*r+9,1),R)
        require(24*d<n if r>=6 else 24*d>=n,"domain")
        require(p==2**r and n-len(R)==4,"sharpness")
        print("r",r,"n,B,gap",n,b,d,"kept",len(R),"equality subsets",p)


def quotient_trap():
    arms={(i,j) for i,j in product(range(3),repeat=2) if (i==0)!=(j==0)}
    corners=set(product([1,2],repeat=2))
    R=layer(arms,0)
    for h in range(16):
        R |= layer(arms,5*3**h)
    S=R | {(0,0,1)} | layer(corners,2)
    n,b,d=law.stats(S,T)
    require(24*d<n,"inside strict domain")
    require(height_test(S,(73,149,3),R)==2**17,"coset test")
    def free_heights(X):
        H={(x[2],) for x in X}
        return Law(0).free(H)
    require({0,1,2}<={x[2] for x in S} and not free_heights(S) and free_heights(R),"wrong quotient")
    # No alternate axes of this T change the height quotient.
    require({x[2] for x in T}=={0} and
            {((i-u)%3,(j-v)%3) for i,j,_ in T for u,v,_ in T}==set(product(range(3),repeat=2)),
            "differences generate the whole plane")
    print("wrong quotient rejected",n,b,d,"kept",len(R),"original 0,1,2")


def branches():
    Z=Law(13)
    U={(i,) for i in [0,1,3,9]}
    A={(i,) for i in [0,1,4]}
    require(law.square_type(T)=="plane","permuted axes")
    bad=Law(2,2)
    require(not bad.free(unit) and all(bad.plus(x,z)!=bad.plus(y,y)
            for x,y,z in permutations(unit,3)) and len(bad.outputs(unit,unit))==4,
            "repeated endpoints are essential")
    print("weak-only four shifts, 4 sums instead of 8")
    require(Z.stats(set(),U)==(0,0,0),"empty boundary")
    require(all((3*i)%13!=0 for i in range(1,13)),"no order three")
    require(not any(Z.all_equal(set(),U)),"no nonempty subset")
    for laws,S,shifts in [(Z,A,U)]+[(Law(n,m),unit,unit) for n,m in [(4,4),(5,3),(3,5),(17,4)]]:
        n,b,d=laws.stats(S,shifts)
        require(n<=24*d and 49*n<=24*b and laws.all_equal(S,shifts)==[set()],"outside")
        shape=laws.square_type(shifts)
        require(shape==("not square" if laws==Z else "other square"),"actual branch")
        print("outside",shape,laws.orders,"n,B,gap",n,b,d)
    C=Law(3,3,3)
    S=set(product((0,1),repeat=3))
    for k in [5,6,8]:
        shifts=set(sorted(S)[:k])
        n,b,d=C.stats(S,shifts)
        require(C.all_equal(S,shifts)==[set()],"many-shift equality")
        print("columns",k,"n,B,gap",n,b,d)
    require(law.stats(layer(good,0),T)==(4,8,0),"four fail five rule")
    require(4>7*(8-2*4),"bad change to shift count")
    print("PASS empty strictness, 7 bound fails with four, distinct cases")


if __name__=="__main__":
    require(argv[1:] in ([],["pilot"]),"mode")
    branches()
    if not argv[1:]:
        sharp()
        quotient_trap()
    print("PASS literal checks")
