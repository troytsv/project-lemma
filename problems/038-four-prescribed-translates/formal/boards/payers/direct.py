"""Reconstruct every selected charge from literal ordered sum fibers."""
from collections import Counter,defaultdict
from itertools import permutations,product


def require(check,why):
    if not check:
        raise ValueError(why)


def audit(m,S,T):
    def add(x,y):return tuple((i+j)%m for i,j in zip(x,y))
    def move(x,u,v):return tuple((i+j-k)%m for i,j,k in zip(x,u,v))
    def free(A):return all(move(x,x,y) not in A for x,y in permutations(A,2))
    require(free(S) and free(T) and len(T)==4 and
            len({move((0,0,0),i,j) for i,j in permutations(T,2)})==12,"assumptions")
    F=defaultdict(dict)
    for x,t in product(S,T):
        F[add(x,t)][t]=x
    A={(x,t):set(F[add(x,t)])-{t} for x,t in product(S,T)}
    h=Counter(map(len,F.values()))
    gap=len(F)-2*len(S)
    require(h[1]<=4*gap and h[3]<=2*gap and h[1]-h[3]-2*h[4]==2*gap,"multiplicities")
    lone={z:next(iter(p.items())) for z,p in F.items() if len(p)==1}
    U={x for _,x in lone.values()}
    pairs={x:[(i,j,k,d) for i,j,k,d in permutations(T) if i in A[x,j] and i in A[x,k]]
           for x in S-U}
    V={x for x in pairs if pairs[x]}
    P=S-U-V
    direct=defaultdict(dict)
    for x in P:
        for q,p,k,l in permutations(T):
            if any(A[x,i]!={j} for i,j in [(q,p),(p,k),(k,l),(l,q)]):continue
            y=F[add(x,q)][p]
            if l in A[y,k] or k in A[y,l]:continue
            require(y in U|V and A[y,p]=={q} and {i for i in T if q in A[y,i]}=={p},"direct")
            require(direct[y].setdefault(p,x)==x,"double direct")
    require(all(len(direct[x])<=1 for x in V) and
            {x for B in direct.values() for x in B.values()}==P,"cover P")
    solo=defaultdict(dict)
    triples={}
    kinds=Counter(P=len(P),V=len(V),PV=sum(len(direct[x]) for x in V))
    def pay(tag,x,y,s,p):
        z=add(y,s)
        require(lone[z]==(s,y) and p!=s,"singleton")
        # Decode x solely from S, T and the slot (z,p), with no use of tag.
        if s in A[y,p]:
            actual="A"
            decoded=F[add(y,p)][s]
        else:
            q,=A[y,p]
            t,=T-{p,q,s}
            v=F[add(y,p)][q]
            if move(v,s,q) in S:
                actual="B"
                decoded=v
            else:
                actual="D"
                decoded=move(v,s,t)
                kinds["need_correction"]+=int(v!=x)
        require((tag,x)==(actual,decoded),(tag,x,y,s,p,actual,decoded))
        require(solo[z].setdefault(p,x)==x,"slot collision")
        kinds[tag]+=1

    for x in V:
        for i,j,k,d in pairs[x]:
            r,u=move(x,j,i),move(x,k,i)
            if not A[r,j]:pay("A",x,r,j,i)
            if not A[u,k]:pay("A",x,u,k,i)
            if not A[r,j] or not A[u,k]:continue
            z=add(x,d)
            if len(F[z])==3:
                missed,=T-set(F[z])
                candidates={v for t,v in F[z].items() if move(v,missed,t) in S}
                require(missed==i and candidates=={x},"triple recovery")
                require(triples.setdefault(z,x)==x,"triple collision")
                kinds["triple"]+=1
                continue
            require(len(F[z])==2 and i not in F[z],"double")
            if j not in F[z]:j,k=k,j
            v=F[z][j]
            w=move(v,i,k)
            if w in S:pay("D",x,w,j,k)
            else:pay("B",x,v,i,j)
    require(set(triples.values())|{x for B in solo.values() for x in B.values()}==V,"cover V")
    bill=Counter((len(solo[z]),len(direct[y])) for z,(s,y) in lone.items())
    require(all(2*v+p<=4 for v,p in bill),"joint bill")
    require(len(S)<=5*h[1]+2*h[3]<=24*gap,"final")
    return kinds,bill


def cases():
    u,v,w=(1,0,0),(0,1,0),(0,0,1)
    T={(0,0,0),u,v,w}
    for m in [6,7,11]:
        B={u,v,w,(2,0,0),(1,m-1,0)}
        E=B|{(0,2,0),(0,0,2)}
        # Four forks: immediately singleton, triple, absent second step, present step.
        for S in (B,E|{(1,0,m-1)},E,E|{(2,m-1,m-1)}):
            yield m,S,T
            if m>=7:
                yield m,S|{(3,m-1,0),(2,1,m-1),(2,0,1)},T
        yield m,{(0,0,0),(1,m-1,0),(0,1,m-1),w,(m-1,0,0)},T
    # Three earlier boundary witnesses from group/jobs/claims1.log,
    # d2bbf65700febd2460f8d7f29902fc355c433622b03d8f43a1dce7e12b95540c.
    # Include the literal sets so the replay needs no generated log.
    yield 7,{
        (0, 0, 0), (0, 1, 5), (0, 1, 6), (1, 1, 6), (1, 5, 0),
        (1, 6, 0), (1, 6, 1), (2, 6, 6), (5, 0, 1), (6, 0, 1),
        (6, 1, 1), (6, 2, 6), (6, 6, 2),
    },T
    yield 7,{
        (0, 0, 0), (0, 1, 5), (0, 1, 6), (1, 1, 6), (1, 5, 0),
        (1, 5, 2), (1, 6, 0), (1, 6, 1), (2, 6, 0), (3, 5, 0),
        (5, 0, 1), (6, 0, 1), (6, 1, 1), (6, 2, 6), (6, 6, 2),
    },T
    yield 6,{
        (0, 0, 0), (0, 1, 0), (0, 1, 5), (1, 0, 4), (1, 0, 5),
        (1, 1, 4), (1, 1, 5), (2, 0, 5), (2, 5, 0), (3, 0, 4),
    },T


def main():
    k,b=Counter(),Counter()
    count=0
    for m,S,T in cases():
        for left,right in [((0,0,0),(0,0,0)),((2,3,5),(1,4,0)),((1,0,5),(4,2,3))]:
            def shift(X,d):return {tuple((a+u)%m for a,u in zip(x,d)) for x in X}
            c,r=audit(m,shift(S,left),shift(T,right))
            k.update(c)
            b.update(r)
            count+=1
    print("literal pairs",count,"fork witnesses",dict(k),"bills",sorted(b.items()))
    require(min(k[l] for l in ("A","B","D","triple","P","V","PV"))>0,"case coverage")
    require(k["need_correction"]==k["D"],"negative shortcut")
    require({(0,3),(1,2),(2,0)}<=set(b),"border")
    print("PASS all charged rows decoded, dropping the D correction rejected")


if __name__=="__main__":
    main()
