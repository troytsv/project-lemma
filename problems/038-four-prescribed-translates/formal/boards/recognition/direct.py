"""Literal checks for the four-shift recognition rules.

Only ordered pairs of group elements are used to get the multiplicities.
The comparison of greatest subsets searches all subsets independently
inside each connected component of the incidence relation.
"""
from collections import Counter, defaultdict
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")


def subsets(items):
    pieces=sorted(items)
    for count in range(1<<len(pieces)):
        yield frozenset(x for i,x in enumerate(pieces) if (count>>i)&1)


class Add:
    def __init__(self,*moduli):
        self.dims=moduli
        self.zero=(0,)*len(moduli)

    def op(self,p,q,s=1):
        return tuple((x+s*y)%d if d else x+s*y
                     for x,y,d in zip(p,q,self.dims,strict=True))

    def free(self,X):
        # x != y and x+z=2y imply a forbidden progression, even if x=z.
        return all(x==y or self.op(self.op(y,y),x,-1) not in X for y in X for x in X)

    def sq(self,T):
        # A basis of a 3-plane is tested by its nine distinct linear combinations.
        for x,y,z in product(T,repeat=3):
            a=self.op(y,x,-1)
            b=self.op(z,x,-1)
            if any(self.op(self.op(v,v),v)!=self.zero for v in (a,b)):continue
            if T!={x,y,z,self.op(y,b)}:continue
            pa=[self.zero,a,self.op(a,a)]
            pb=[self.zero,b,self.op(b,b)]
            if len({self.op(c,d) for c,d in product(pa,pb)})==9:return True
        return False

    def board(self,S,T):
        cells=defaultdict(list)
        for x,y in product(S,T):
            cells[self.op(x,y)].append((x,y))
        kept=set(S)
        for labels in cells.values():
            if len(labels)==1:
                kept.discard(labels[0][0])
        return cells,kept

    def greatest(self,S,T):
        nb={x:{self.op(x,i) for i in T} for x in S}
        unseen=set(S)
        ans=set()
        while unseen:
            comp={unseen.pop()}
            outputs=set()
            while True:
                outputs.update(*(nb[x] for x in comp))
                side={x for x in unseen if outputs & nb[x]}
                if not side:break
                comp.update(side)
                unseen.difference_update(side)
            # Disjoint component sumsets, and no negative component excess
            # from any candidate subset. Thus equality holds exactly when
            # all components meet their own floor.
            assert len(comp)<=12
            good=[]
            for U in subsets(comp):
                d=len(set().union(*(nb[x] for x in U)))-2*len(U)
                assert d>=0
                if not d:good.append(U)
            best=set().union(*good)
            assert best in good
            ans.update(best)
        return ans

    def check(self,S,T,test=None):
        assert len(T)==4 and self.free(S) and self.free(T)
        square=self.sq(T) if test is None else test
        data,untouched=self.board(S,T)
        actual=self.greatest(S,T)
        assert actual==(untouched if square else set())
        n,B=len(S),len(data)
        m=Counter(map(len,data.values()))
        d=B-2*n
        assert d>=0 and m[1]==2*d+m[3]+2*m[4] and m[1]<=4*d
        assert (d==0)==(m[1]==0)
        assert n-len(untouched)<=m[1]
        if not square:assert n<=5*m[1]
        if 20*d<n:assert 5*m[1]<n
        if 5*m[1]<n:assert square and actual
        return n,B,m[1],len(actual)


def lifted(P,h):
    return {p+(h,) for p in P}


Q={(0,0),(1,0),(0,1),(1,1)}
C={(1,0),(2,0),(0,1),(0,2)}
D=set(product((1,2),repeat=2))
g=Add(3,3,0)
T=lifted(Q,0)
assert g.sq(T) and g.check(set(),T)==(0,0,0,0)
for r in (0,1,4,5,6,17):
    expected=set().union(*(lifted(C,3**j) for j in range(r)))
    top=lifted(Q,3**r)
    X=expected|top
    row=g.check(X,T)
    assert row==(4*r+4,8*r+9,4,4*r)
    cells,filtered=g.board(X,T)
    assert filtered==expected
    assert {z for z,v in cells.items() if len(v)==1}=={g.op(p,(p[0],p[1],0)) for p in top}
    n,b,u,v=row
    assert (5*u<n)==(20*(b-2*n)<n)==(r>=5)
    assert (6*u<n)==(24*(b-2*n)<n)==(r>=6)
    if r==5:
        # Translate S and T independently; the recovered rows translate with S.
        shift=(2,2,-4)
        moved={g.op(x,shift) for x in X}
        shifts={g.op(t,(1,2,11)) for t in T}
        assert g.check(moved,shifts)==row
        assert g.greatest(moved,shifts)=={g.op(x,shift) for x in expected}
        assert {g.check(X-{x},T) for x in top}=={(23,48,5,20)}
    print("height family",r,row)

# The axes can also sit on a strictly larger support whose quotient is not free.
row73=set().union(lifted(C,0),{(0,0,1)},lifted(D,2),
                  *(lifted(C,5*3**j) for j in range(16)))
assert g.check(row73,T)==(73,149,8,68)
kept73=g.greatest(row73,T)
assert kept73=={x for x in row73 if x[2] not in (1,2)}
height=Add(0)
assert not height.free({(x[2],) for x in row73})
assert height.free({(x[2],) for x in kept73})
print("quotient neighbor",len(row73),len(kept73))

# More than four shifts changes the singleton problem, even with both
# sets progression free. Use all 256 ordered representations.
wide=Add(3,3,3,3)
X={x+y for x,y in product(C,C)}
Y={x+y for x,y in product(Q,Q)}
assert wide.free(X) and wide.free(Y)
occ,untouched=wide.board(X,Y)
assert len(X)==len(Y)==16 and Counter(map(len,occ.values()))=={4:64} and untouched==X
assert len(occ)>2*len(X)
print("16 shifts",len(occ),"every multiplicity is four")

def Z(X):
    return {(x,) for x in X}


z=Add(0)
cols=Z((0,1,10,100))
assert len({z.op(i,j,-1) for i,j in product(cols,repeat=2) if i!=j})==12
minor=Z((-88,-7,1,2,102))
m=z.check(minor,cols)
assert m==(5,16,12,0)
assert z.board(minor,cols)[1]==Z((2,))
assert len(z.board(Z((2,)),cols)[0])==4
print("outside with a full row",m,"ungated filter keeps 2")

# Both orientations in the worked fork. Reconstruct the arrows from the
# ordered pairs, including the excluded 2i-2j and 2i-2k rather than
# declaring one of the triple's two other actual rows absent.
shifts={0,1,10,100}
ex={-108,-99,-88,-9,-7,1,2,10,20,100,102,200}
example=z.check(Z(ex),cols)
representations=defaultdict(set)
for p,q in product(ex,shifts):
    representations[p+q].add((p,q))
assert representations[1]=={(1,0),(-9,10),(-99,100)}
assert all(1-j in ex and 2-2*j not in ex for j in (10,100))
arrows=lambda y:{(p,q) for p,q in product(shifts,repeat=2) if p!=q and y+p-q in ex}
assert arrows(2)=={(0,1),(1,10),(10,100),(100,0)}
assert {-89,91}.isdisjoint(ex)
assert {(10,1),(100,1)}<=arrows(1)
for j,k in ((10,100),(100,10)):
    y=1-j
    assert y+k not in ex and 2-j-k in ex
    arrow=arrows(y)
    assert arrow=={(j,0),(j,k),(1,k)}
    assert representations[y+k]=={(y,k)}
    sources={u for u in shifts if not any(q==u for _,q in arrow)}
    candidate={u for u in sources if sum(p==u for p,q in arrow)==2}
    assert sources=={1,j} and candidate=={j} and {y+p for p in candidate}=={1}
    print("charge example",example,"destination",y+k,"sources",sorted(sources),"triple",y+j)

def unit():
    return set(product(range(2),repeat=2))


def levels(P):
    return {(x,i) for i,layer in enumerate(P) for x in layer}


# Tight local runs with no, one or both end columns full. The elements
# here are genuine integer-grid rows of two colors, with a=basis(1).
flat=Add(0,0)
for (A,B),p,ell,left,right in [
        (({0,1,4,5},{2,3,6,7}),0,8,0,0),
        (({0,1,3,4},{0,2,5,6}),1,6,2,0),
        (({0,1,4,5},{0,2,3,5}),1,4,2,2)]:
    S=levels([A,B])
    shape=flat.check(S,unit())
    counts=Counter(x for x,y in S)
    assert [counts[i] for i in range(p-1,p+ell+1)]==[left]+[1]*ell+[right]
    assert ell==8-left-right
    if ell==6:
        assert all(not flat.free(S|{(7,y)}) for y in (0,1))
    print("saturated interval",left,ell,right,shape)

# Two traversals may end at the same exterior site. The two sums differ.
wrap=Add(5,0)
S=levels(({1,2},{3,4}))
assert wrap.check(S,unit())==(4,11,6,0)
cycle,_=wrap.board(S,unit())
assert len(cycle[(0,1)])==len(cycle[(1,1)])==1
# At order four, the condition d*a != 0 for d=4 cannot be dropped.
short=Add(4,0)
S=levels(({0,1},{2,3}))
assert short.check(S,unit())==(4,10,4,0)
assert all(sum((i%4,y) in S for y in (0,1))==1 for i in range(9))
print("cyclic neighbors C5 and C4 passed")

# Ban the two tempting weakenings separately as well as both at once.
f2=Add(2,2)
all2=unit()
assert not f2.free(all2)
assert all(f2.op(x,w)!=f2.op(y,y) for x,y,w in product(all2,repeat=3)
           if len({x,y,w})==3)
assert len(f2.board(all2,all2)[0])==4
badrow=Z(range(13))
goodcol=Z((0,1,3,4))
mod13=Add(13)
assert mod13.free(goodcol) and not mod13.free(badrow) and not mod13.sq(goodcol)
assert mod13.board(badrow,goodcol)[1]==badrow
mod4=Add(4)
tworows=Z((0,1))
all4=Z(range(4))
assert mod4.free(tworows) and not mod4.free(all4) and not mod4.sq(all4)
assert mod4.board(tworows,all4)[1]==tworows
print("coincident endpoints and single-hypothesis failures passed")

# Exhaust all subsets of the nine-element plane, with the actual labels.
def all_sets():
    trial=Add(3,3)
    H=set(product(range(3),repeat=2))
    d=[s for s in subsets(H) if trial.free(s)]
    e=[s for s in d if len(s)==4]
    assert len(e)==54 and len(d)==172
    for Y in e:
        assert trial.sq(Y)
        for X in d:
            trial.check(X,Y,True)
    print("all free plane boards",len(e)*len(d))


all_sets()
print("PASS physical controls")
