"""Original finite tables. No Lean imports, proof predicates, generators or graph packages."""
from collections import Counter
from itertools import combinations, product
import json
import sys
import time

if not __debug__:
    raise SystemExit("assertions must be enabled")


def subsets(A):
    for size in range(len(A)+1):
        yield from map(frozenset,combinations(A,size))


def table(factors):
    points = list(product(*(range(n) for n in factors)))
    return points, {(a,b):tuple((x+y)%m for x,y,m in zip(a,b,factors))
                    for a in points for b in points}


def allowed(A, add, strict=True):
    return all(add[x,z] != add[y,y] or (x==y==z if strict else len({x,y,z}) < 3)
               for x in A for y in A for z in A)


def assemble(S,T,add):
    return {x:frozenset(add[x,t] for t in T) for x in S}


def union(rows, X):
    return frozenset().union(*(rows[x] for x in X))


def graph(rows):
    # Process the actual incidence edges and count redundant ones, keeping
    # left and right vertices disjoint even when their group values coincide.
    par, rejected = {}, []
    def root(v):
        if v not in par:
            par[v] = v
        while v != par[v]:
            v = par[v]
        return v
    for x,labels in rows.items():
        for y in labels:
            a,b = root((0,x)),root((1,y))
            if a == b:
                rejected.append((0,x))
            else:
                par[b] = a
    rank = Counter(root(v) for v in rejected)
    groups = {}
    for x in rows:
        groups.setdefault(root((0,x)), set()).add(x)
    return {frozenset(X):rank[k] for k,X in groups.items()}


def direct(rows):
    # Interpret the public cut, separation and all-subset peeling tests literally.
    X = frozenset(rows)
    sums = {A:union(rows,A) for A in subsets(X)}
    components = {}
    for C,Y in sums.items():
        if not C or Y & sums[X-C]:
            continue
        if any(not (sums[A] & sums[C-A]) for A in subsets(C) if A and A!=C):
            continue
        peels = all(any(len(rows[x] & sums[B-{x}]) <= 1 for x in B)
                    for B in subsets(C) if B)
        components[C] = 0 if peels else 1
    return components


def packing(rows):
    # Alternating-path matching on two copies of each row.
    owner = {}
    def augment(index, seen):
        for label in rows[index[0]]:
            if label in seen:
                continue
            seen.add(label)
            if label not in owner or augment(owner[label],seen):
                owner[label] = index
                return True
        return False
    slots = list(product(rows,(0,1)))
    for slot in slots:
        if not augment(slot,set()):
            return False
    assert len(owner) == len(slots) and set(owner.values())==set(slots)
    assert all(y in rows[x] for y,(x,_) in owner.items())
    return True


def verify(rows):
    N = len(rows)
    assert all(len(row)==3 for row in rows.values())
    Y = union(rows,rows)
    cc = graph(rows)
    assert cc == direct(rows)
    assert all(0<=v<=1 and len(union(rows,C))==2*len(C)+1-v for C,v in cc.items())
    assert len(Y) == 2*N + list(cc.values()).count(0)
    assert packing(rows)
    return len(Y),len(cc),sum(cc.values())


def integer(S,T,valid=True):
    S,T=frozenset(S),frozenset(T)
    add={(x,y):x+y for x in S|T for y in S|T}
    assert (allowed(S,add) and allowed(T,add) and len(T)==3)==valid
    return assemble(S,T,add)


def boundaries():
    T={0,1,3}
    assert verify(integer(set(),T)) == (0,0,0)
    assert verify(integer({3},T)) == (3,1,0)
    assert verify(integer({0,10},T)) == (6,2,0)
    assert verify(integer(T,T)) == (6,1,1)
    # Three rows share 0 and still form an incidence tree.
    star=integer({0,-1,-3},T)
    assert len(set.intersection(*(set(A) for A in star.values()))) == 1
    assert verify(star)==(7,1,0)
    # A leaf at -2 does not imply acyclicity.
    tail=integer({-2,0,1,3},T)
    assert tail[-2] & union(tail,T)=={1} and verify(tail)==(8,1,1)
    assert verify(integer({-2,0,1,3,100},T))==(11,2,1)
    # Matching just the cardinality is possible over Z. Preserving only the
    # first three of the four named ternary coincidences is possible too.
    assert verify(integer({0,1,3,4},T)) == (8,1,1)
    a,b,c,d,p,q = 0,1,3,7,1,4
    partial = integer({a,b,c,d},{0,p,q})
    assert a+p==b and c+q==d and a+q==c+p and b+p!=d+q and p!=q
    assert verify(partial) == (9,1,0)
    counts=Counter(v for r in partial.values() for v in r)
    assert {v for v,k in counts.items() if k==2} == {1,4,7}
    # Dropping either hypothesis or reducing the number of shifts.
    for S,U,count in [(set(range(4)),T,7),({0,1,3,4},{0,1,2},7),({0,1},{0,1},3)]:
        rows=integer(S,U,False)
        assert len(union(rows,S))==count < 2*len(S) and not packing(rows)
    pts,add=table((8,))
    X=frozenset(map(pts.__getitem__,T))
    assert allowed(X,add)
    rows=assemble(X,X,add)
    assert {x[0] for x in union(rows,X)}=={0,1,2,3,4,6}
    assert verify(rows)==(6,1,1)
    pts,add=table((2,2))
    X=frozenset(pts[:3])
    assert allowed(X,add,False) and not allowed(X,add)
    rows=assemble(X,X,add)
    assert len(union(rows,X))==4 and not packing(rows)
    _,add=table((3,3))
    a,b,c,d=(1,0),(2,0),(0,1),(0,2)
    X,Y=frozenset([a,b,c,d]),frozenset([(0,0),a,c])
    assert allowed(X,add) and allowed(Y,add)
    assert add[a,a]==b and add[c,c]==d and add[a,c]==add[c,a] and add[b,a]==add[d,c]
    rows=assemble(X,Y,add)
    assert verify(rows)==(8,1,1)
    assert union(rows,X)=={(0,0),a,b,c,d,(1,1),(2,1),(1,2)}
    print("boundary controls passed: empty, singleton, two trees, equality, shared hub, tail, mixed, "
          "both hypotheses, two shifts, cyclic eight, binary failure, ternary collisions and deletion")


def exhaustive(factors):
    vertices,add=table(factors)
    families=[A for A in subsets(vertices) if allowed(A,add)]
    triples=[T for T in families if len(T)==3]
    hits=Counter()
    for S in families:
        for T in triples:
            k,c,u=verify(assemble(S,T,add))
            hits.update({"cases":1,"rows":len(S),"trees":c-u,"unicyclic":u,"empty":not S,
                         "nonempty_equal":bool(S) and k==2*len(S)})
    assert hits["cases"]==len(families)*len(triples)
    # Strong progression-freeness makes doubling injective on each set.
    # The double image only has two elements in C2 × C4.
    if factors == (2,4):
        assert len({add[x,x] for x in vertices}) == 2
        assert not triples and len(families)==25
    else:
        assert triples and hits["nonempty_equal"] >= len(triples)
    print(factors,"all S",len(families),"all T",len(triples),json.dumps(hits,sort_keys=True))
    return hits


if __name__=="__main__":
    t=time.process_time()
    boundaries()
    if sys.argv[1]=="all":
        total=Counter()
        for dims in [(8,),(3,3),(10,),(11,),(2,2,3),(2,4),(4,4)]:
            total.update(exhaustive(dims))
        print("TOTAL",json.dumps(total,sort_keys=True))
    else:
        assert sys.argv[1]=="pilot"
    print("controls CPU",round(time.process_time()-t,4))
