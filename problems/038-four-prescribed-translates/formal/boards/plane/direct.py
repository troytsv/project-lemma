"""Independent fixed-board checks. Count row/shift pairs before using XOR or slots."""
from collections import Counter
from itertools import product,permutations


def verify(ok, detail):
    if not ok:
        raise ValueError(detail)


def board(name,mod,S,T,t,a,b,expected,*,fail=(),holes=0,three_unpaid=None,blocks=None):
    G=set(product(*(range(m) for m in mod)))
    zero=(0,)*len(mod)
    def add(*vs):
        return tuple(sum(x)%m for x,m in zip(zip(*vs),mod))
    def k(v,i):
        return tuple((n*i)%m for n,m in zip(v,mod))
    def sub(v,w):
        return add(v,k(w,-1))
    def prog(U):
        return [(x,y,z) for x,y,z in product(U,repeat=3)
                if (x!=y or y!=z) and add(x,z)==add(y,y)]
    def short(v):
        return any(k(v,i)==zero for i in range(1,5))
    def order(v):
        return next(i for i in range(1,len(G)+1) if k(v,i)==zero)
    verify(S<=G and T<=G and len(T)==4 and t in T and {a,b}<=G,name)
    verify(T=={t,add(t,a),add(t,b),add(t,a,b)},name)
    # Try every origin and both edge orientations in T, including other presentations.
    special=False
    for o,i,j in permutations(T,3):
        p,q=sub(i,o),sub(j,o)
        if T=={o,i,j,add(o,p,q)} and order(p)==order(q)==3 and p!=k(q,-1):
            special=True
    badrows,badcols=prog(S),prog(T)
    counts=Counter(add(x,j) for x in S for j in T)
    hist=Counter(counts.values())
    verify(hist==expected and sum(counts.values())==4*len(S),(name,hist,expected))
    odd=hist[1]+hist[3]
    gap=max(0,len(counts)-2*len(S))
    fail=set(fail)
    issues={"row":badrows,"shift":badcols,"plane":special,"odd":odd>6*gap,"bound":len(S)>24*gap}
    verify({c for c in issues if issues[c]}==fail,(name,issues,fail))
    # Our weak-freeness controls lose only progressions with coincident endpoints.
    verify(all(x==z for x,_,z in badrows+badcols),name)
    # Use a long axis first where possible, exactly as needed in the branch split.
    if short(a) and not short(b):
        a,b=b,a
    X={x for x in G if (x in S)!=(add(x,b) in S)}
    Y={x for x in G if (x in X)!=(add(x,a) in X)}
    for x in G:
        z=add(x,t,a,b)
        verify(counts[z]==len([j for j in T if sub(z,j) in S]),(name,z))
        verify((x in Y)==(counts[z] in (1,3)),(name,x,z))
    verify(len(Y)==odd,name)
    if not badrows:
        endpoints={x if x in S else add(x,b) for x in X}
        verify(endpoints==S and len(X)>=len(S),(name,"endpoints"))
    # Test both directions of the four-slot cover at every live label.
    def pay(n):
        return {add(z,k(a,-i if z in X else 1+i)) for z in Y for i in range(n)}
    full={x for x in X if all(add(x,k(a,i)) in X for i in range(-4,5))}
    verify(X-pay(4)==full and len(full)==holes,(name,full,X-pay(4)))
    if three_unpaid is not None:
        verify(len(X-pay(3))==three_unpaid,(name,X-pay(3)))
    if not short(a) and not badrows:
        verify(not full and len(S)<=len(X)<=4*odd,(name,"long"))
    if short(a) and short(b) and order(a)>=3 and order(b)>=3:
        H={add(k(a,i),k(b,j)) for i in range(4) for j in range(4)}
        verify(len(H)<=16 and all(add(h,v) in H for h in H for v in (a,b)),name)
        pieces={frozenset(add(x,h) for h in H) for x in S}
        used=set()
        verify((len(H),len(pieces))==blocks,(name,len(H),len(pieces)))
        for A in pieces:
            R=A&S
            sums={add(x,y) for x in R for y in T}
            verify(not (used&sums) and 0<len(R)<=16,name)
            used|=sums
            if not (special or badrows or badcols):
                verify(len(sums)>2*len(R),(name,R,"local"))
        verify(used==set(counts),name)
        if not (special or badrows or badcols):
            verify(len(S)<=16*gap and len(pieces)<=gap,name)
    print(name,"orders",order(a),order(b),"rows",len(S),"sums",len(counts),
          "m1..m4",*(hist[i] for i in range(1,5)),"changes",len(X),len(Y),
          "unpaid",len(full),"issues",sorted(fail))


def words():
    def steps(w):
        return {d for d in range(1,5) for i in range(len(w)-2*d) if w[i]==w[i+d]==w[i+2*d]}
    verify(not steps("00110011") and steps("001100110")=={4},"step-four boundary")
    verify(all(steps(w) for w in product((0,1),repeat=9)),"nine-color argument")
    print("512 binary words passed. 00110011 avoids all triples, 001100110 requires step four.")


if __name__=="__main__":
    t,a,b=(0,0),(1,0),(0,1)
    U={t,a,b,(1,1)}
    L={t,a,b}
    q={(0,0),(1,0),(2,1),(3,1)}
    board("order-four",(4,3),q,{(1,2),(2,2),(1,0),(2,0)},(1,2),a,b,{1:4,2:6},holes=4,blocks=(12,1))
    board("order-five-second",(3,5),L,{(2,4),(0,4),(2,0),(0,0)},(2,4),a,b,{1:5,2:2,3:1})
    board("order-five-quad",(5,5),U,U,t,a,b,{1:4,2:4,4:1})
    board("order-six",(6,3),L,U,t,a,b,{1:5,2:2,3:1})
    board("order-six-lift",(6,3),{(1,0),(4,0),(2,0),(5,0),(0,1),(3,1),(0,2),(3,2)},
          U,t,a,b,{2:16},fail=["row","bound"],holes=12)
    board("order-eight-wrap",(8,3),{(0,0),(1,0),(7,1),(2,1)},U,t,a,b,{1:8,2:4})
    board("order-eight-repeated",(8,3),{(i,int(c)) for i,c in enumerate("00110011")},
          U,t,a,b,{1:8,2:12},fail=["row"],holes=8)
    board("eight-live",(17,3),{((i+13)%17,int(c)) for i,c in enumerate("00110011")},
          U,t,a,b,{1:10,2:11},three_unpaid=2)
    board("two-blocks",(4,4,5),{(x,(y+j)%4,2*j) for x,y in q for j in range(2)},
          {(3,0,1),(0,0,1),(3,1,1),(0,1,1)},(3,0,1),(1,0,0),(0,1,0),{1:8,2:12},
          holes=8,blocks=(16,2))
    board("dependent-box",(4,2),{t},{t,a,(1,1),(2,1)},t,a,(1,1),{1:4},fail=["shift"],blocks=(8,1))
    board("weak-both",(2,2),{t,a},U,t,a,b,{2:4},fail=["row","shift","bound"],holes=4)
    board("plane-exception",(3,3),{(1,0),(2,0),(0,1),(0,2)},U,t,a,b,{2:8},
          fail=["plane","bound"],holes=6,blocks=(9,1))
    board("empty-short",(4,3),set(),U,t,a,b,{},blocks=(12,0))
    board("empty-long",(5,3),set(),U,t,a,b,{})
    words()
    print("PASS 14 fixed boards")
