"""Independent finite controls. Count literal ordered pairs, without proof outputs."""
from collections import Counter, defaultdict
from itertools import combinations, product


def need(ok, item):
    if not ok:
        raise RuntimeError(item)


def subsets(space, k=None):
    sizes = range(1, len(space)+1) if k is None else [k]
    return (frozenset(s) for n in sizes for s in combinations(space,n))


def free(A, add):
    return all(x == y == z or add(x,z) != add(y,y) for y in A for x in A for z in A)


def group(*m):
    space = list(product(*(range(n) for n in m)))
    plus = {(x,y): tuple((a+b)%n for a,b,n in zip(x,y,m)) for x in space for y in space}
    def add(x,y):
        return plus[x,y]
    def neg(x):
        return tuple(-a % n for a,n in zip(x,m))
    return space, add, neg


def sums(S,T,add):
    return Counter(add(x,t) for x in S for t in T)


def direct_plane():
    # Every nonempty set of rows against every four-set of shifts, including
    # invalid inputs. The expected family comes from geometry alone.
    points, add, neg = group(3,3)
    origin = (0,0)
    squares = defaultdict(set)
    for a,b in product(points[1:],repeat=2):
        if a in {b,neg(b)}:
            continue
        corners = [origin,a,b,add(a,b)]
        for t in points:
            T = frozenset(add(t,y) for y in corners)
            for c in points:
                S = frozenset(add(c,x) for x in [a,neg(a),b,neg(b)])
                squares[T].add(S)
    need(len(squares) == 54 and all(len(v)==9 for v in squares.values()),"axes")
    live = {A:free(A,add) for A in subsets(points)}
    counts = Counter()
    for T in subsets(points,4):
        for S in live:
            counts["pairs"] += 1
            n = sums(S,T,add)
            eq = len(n) == 2*len(S)
            physical = live[T] and live[S] and eq
            need(physical == (S in squares.get(T,())),(T,S))
            if not (live[T] and live[S]):
                counts["invalid_equal"] += eq
                continue
            counts["valid"] += 1
            need(len(n) >= 2*len(S),"lower bound")
            if eq:
                counts["equal"] += 1
                need(set(n.values()) == {2},"multiplicities")
                for V in subsets(T,3):
                    need(sums(S,V,add).keys() == n.keys(), "all triples cover")
                for x in S:
                    arrows = {}
                    for t in T:
                        (u,) = [v for v in T if v!=t and add(add(x,t),neg(v)) in S]
                        arrows[t] = u
                    start = next(iter(T))
                    orbit = [start]
                    for _ in range(4):
                        orbit.append(arrows[orbit[-1]])
                    need(orbit[-1]==start and set(orbit)==T,"not a 4-cycle")
                    counts["repeated_differences"] += len({add(v,neg(w)) for v,w in arrows.items()})<4
            elif len(S)==4:
                need(len(n)==9,"neighbor")
                counts["nine"] += 1
    need((counts["pairs"],counts["valid"],counts["equal"],counts["nine"]) ==
         (511*126,171*54,486,2430), counts)
    need(counts["invalid_equal"] > 0 and counts["repeated_differences"]>0,counts)
    S = {(0,0),(0,1),(1,0),(1,1)}
    cycle = [(0,0),(2,2),(1,2),(0,1),(0,0)]
    T = set(cycle)
    need(set(points)-sums(S,T,add).keys()=={(2,1)} and len(sums(S,S,add))==9,"missing point")
    need([add(t,neg(u)) for t,u in zip(cycle,cycle[1:])]==[(1,1),(1,0),(1,1),(0,1)],
         "opposite arrows may have the same difference")
    print("C3^2",dict(sorted(counts.items())))

def lifts():
    # In C_(3m) x C_3 the quotient by <(m,0),(0,1)> is cyclic of order m.
    # Each occupied coset has nine choices. No section is assumed.
    n = Counter()
    for m, labels in [(2,(0,1)),(3,(0,1)),(4,(0,2)),(4,(1,2)),
                      (9,(0,1,3)),(9,(0,1,2))]:
        points, add, neg = group(3*m,3)
        a,b = (m,0),(0,1)
        t = (1,2)
        T = {t,add(t,a),add(t,b),add(add(t,a),b)}
        need(len(T)==4 and free(T,add),"input shifts")
        images = [[x for x in points if x[0]%m==i] for i in labels]
        ok = free(labels,lambda x,y:(x+y)%m)
        for Z in product(*images):
            S = {add(x,d) for x in Z for d in (a,neg(a),b,neg(b))}
            seen = {x % m for x,y in S}
            need(seen==set(labels) and len(S)==4*len(Z),"occupied")
            need(free(S,add)==ok,("quotient",m,Z))
            U = sums(S,T,add)
            need(len(U)==8*len(Z) and set(U.values())=={2},"sumset")
            n["pass" if ok else "fail"] += 1
            if not ok and free(Z,add):
                n["free_centers_in_bad_quotient"] += 1
            if m==2 and Z==((0,0),(1,0)):
                x,y = (2,0),(5,0)
                need(free(Z,add) and not ok and x in S and y in S and add(x,x)==add(y,y),
                     "repeated endpoints")
                n["trap"]+=1
        repeated = {add(x,d) for x in [(0,0),a] for d in (a,neg(a),b,neg(b))}
        need(len(repeated)<8,"representatives must be distinct modulo the plane")
    need(n["pass"]==n["fail"]==891 and n["free_centers_in_bad_quotient"]>0 and n["trap"]==1,n)
    print("coset choices",dict(sorted(n.items())))


def boundaries():
    # A parity stencil alone permits a collapsed order-two direction.
    points, plus, _ = group(4)
    A,B = {(0,),(1,)},set(points)
    need(free(A,plus) and not free(B,plus) and set(sums(A,B,plus).values())=={2},"C4")
    need(all(len({v for v in B if plus(x,v) in A})==2 for x in B),"even square")
    need(plus((2,),(2,))==(0,) and plus((1,),(2,))!=(0,), "not order three")
    # If only distinct progressions are forbidden, an even group defeats the conclusion.
    _, add, _ = group(2,2)
    T = {(0,0),(0,1),(1,0),(1,1)}
    S = {(0,0),(1,1)}
    weak = lambda X: all(x==z or add(x,z)!=add(y,y) for x,y,z in product(X,repeat=3))
    need(weak(T) and weak(S) and not free(S,add) and not free(T,add)
         and len(sums(S,T,add))==2*len(S),"weak progression condition")
    # Nonempty rows are essential at five shifts.
    _, add, _ = group(3,3,3)
    cube = list(product(range(2),repeat=3))
    need(free(cube,add),"cube")
    count = 0
    for k in range(5,9):
        for T in subsets(cube,k):
            need(len(sums(set(),T,add))==0,"empty equality")
            for S in subsets(cube):
                need(len(sums(S,T,add))>2*len(S),"five or more")
                count += 1
    need(count==93*255,count)
    print("repeated endpoints C4 and C2^2 checked, strict pairs", count)


if __name__=="__main__":
    direct_plane()
    lifts()
    boundaries()
    print("PASS raw ordered sums, shifts and cosets")
