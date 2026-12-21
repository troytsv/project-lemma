"""Literal controls on prime-field summands. No formal or certificate imports."""
from collections import Counter
from itertools import combinations, product
from functools import lru_cache


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def free(p, B):
    return all((a+c) % p != (b+b) % p for a,c in combinations(B, 2) for b in B)


def image(p, C, a, d):
    return frozenset((a+d*x) % p for x in C)


S = frozenset((0,1,3,12,14,15))
V = S | {17}
PAIRS = ((S,V),(V,S),(V,V))
FITTING = {(image(19,X,a,d), image(19,Y,a,d))
           for a in range(19) for d in range(1,19) for X,Y in PAIRS}


@lru_cache(maxsize=None)
def orbit(p, B):
    return {image(p,B,a,d) for a in range(p) for d in range(1,p)}


def pair(p, A, B):
    A, B = frozenset(A), frozenset(B)
    R = {(x+y) % p for x in A for y in B}
    T = {(x+y) % p for x in A for y in B if x != y}
    u, e, k, n = len(A|B), len(R)-len(T), len(A), len(B)
    require(T <= R and e <= len(A&B), (p,A,B))
    if p > 2:
        C = {x for x in A&B if (2*x) % p not in T}
        O = {(2*x-y) % p for x in C for y in C if x != y}
        require(len(C)==e and free(p,C) and not O & (A|B), ('centres',p,A,B))
        require(R-T=={(2*x)%p for x in C}, 'diagonal')
        if p >= 5 and e >= 3:
            triple = (e == 3 and C in orbit(p,(0,1,3)) and
                      ((p == 7 and u == 3) or (p >= 11 and u == p-5)))
            quad = (e == 4 and ((p==11 and u==4 and C in orbit(p,(0,1,3,4))) or
                               (p==13 and u in (6,7) and C in orbit(p,(0,1,3,9)))))
            require((u+2*e > p) == (triple or quad), ('small loss',p,A,B))
    require(p<5 or u+2*e<=p+2, 'uniform')
    require(e<4 or 3*e*(e-1)<(e+3)*(p-u), 'strict')
    require(u+3*e<=p+11, 'linear')
    if e>=5:
        require(u+2*e<=p, 'capacity')
        require((u+2*e==p)==(p==19 and (A,B) in FITTING), ('pair orbit',p,A,B))
    applicable = ((n>=3 and k+2*n<=p+1) or (n>=6 and k+2*n<=p+2)
                  or (n>=3 and 2*k+3*n+9<=2*p))
    if applicable and len(T)<=k+n-2:
        require(len(R)+2<=p, ('endpoint',p,A,B))
    return k,n,len(T),len(R)


def reflection(p, B):
    n = len(B)
    require(free(p,B), ('AP',p,B))
    F = Counter((2*b-c) % p for b in B for c in B if b!=c)
    D = Counter((b-c) % p for b in B for c in B if b!=c)
    T = n*(n-1)
    E = sum(v*(v-1) for v in F.values())
    X = sum(x*x for x in D.values())
    require(not set(F)&B and sum(F.values())==sum(D.values())==T, 'mass')
    require(E==sum(x*D[(2*d)%p] for d,x in D.items()), 'energy')
    require(E<=X and (X-T)%8==0, 'energy congruence')
    require(3*E <= n*T and (n<4 or 3*E<n*T), 'correlation')
    for d,x in D.items():
        y,z = D[2*d%p],D[3*d%p]
        require(2*x<=n and 2*(x+y)<=n+z, 'arrows')
    for b in B:
        rsum, csum = 0,0
        for v in B-{b}:
            c = sum((b+v-t)%p in B for t in B)
            x = D[(v-b)%p]
            rsum += x
            csum += c
            require(c%2==0 and 2*x+c<=n+2, 'packing')
        require(csum==rsum+n-1, 'row')
    if n>=5:
        require(len(F)>=2*n, 'growth')
        require((len(F)==2*n)==(p==19 and B in orbit(p,tuple(sorted(S)))), 'orbit')
    if n==6:
        require(X<=66 and E<54, 'six')
    require(n<4 or 3*T<(n+3)*len(F), 'strict support')
    U = set(range(p))-F.keys()
    k,m,t,s = pair(p,U,B)
    require(k==p-len(F) and m==s-t==n, 'reverse')
    return n+len(F)


def normalized(p):
    # Every set with at least two elements has a copy containing 0 and 1.
    # Each added point is tested in the three positions of a new progression.
    def visit(B, later):
        yield B
        for i,x in enumerate(later):
            blocked = {v%p for b in B for v in (2*x-b, 2*b-x, (x+b)*((p+1)//2))}
            yield from visit(B|{x}, [y for y in later[i+1:] if y not in blocked])
    return visit({0,1}, [x for x in range(2,p) if x not in {2,p-1,(p+1)//2}])


def run():
    samples = [
        (3,{0,1},{0,1},(2,2,1,3)),
        (7,{0,1,3,4},{0,1},(4,2,4,6)),
        (11,{0,1,2,5},{0,1,2,5},(4,4,6,9)),
        (13,{0,1,3,7,8,9,11},{0,1,3,9},(7,4,9,13)),
        (13,{0,1,3,8,9},{0,1,3,8,9},(5,5,8,12)),
        (19,V,S,(7,6,13,19))]
    for p,A,B,expected in samples:
        require(pair(p,A,B)==expected, ('worked example',p,A,B))
    require(pair(13,{0,1,3,7,8,9},{0,1,3,9})[3]-
            pair(13,{0,1,3,7,8,9},{0,1,3,9})[2]==4, 'six-element union')
    # Both coordinates of Li--Long--Liang v4, Example 2.3, use the same scale.
    A, B = {0,1,2,3,5,6,9}, {0,2,5,6}
    Q = {0,1,3,9}
    require((image(13,A,0,7),image(13,B,0,7))==(Q|{7,8,11},Q),'common scale')
    require(pair(13,A,B)==(7,4,9,13),'original inputs')
    missing=set(range(13))-{(a+b)%13 for a in Q for b in Q}
    outputs={(2*a-b)%13 for a in Q for b in Q if a!=b}
    require(missing=={7,8,11} and len(outputs)==6,'thirteen')
    require(all(len(outputs|{(m-b)%13 for b in Q})==8 for m in missing),'excluded sums')
    require(len(FITTING)==171 and len(orbit(19, tuple(sorted(S))))==57, 'orbit sizes')
    require(len({(2*a-b)%19 for a in S for b in S})==18,'sharp reflections')
    require({(a+b)%19 for a in V for b in S if a!=b}==set(range(19))-{0,2,5,6,9,11},
            'six lost sums')
    require({(a,b) for a,b in product(S,repeat=2) if (b-a)%19 in (1,2)}==
            {(0,1),(1,3),(12,14),(14,15)},'two paths')
    require(image(19,S,15,-1)==S and image(19,V,15,-1)==V,'nonunique map')
    require((V,image(19,S,1,1)) not in FITTING and pair(19,V,image(19,S,1,1))!=(7,6,13,19),
            'cannot translate just one input')
    for A,B in FITTING:
        require(pair(19,A,B)[2:]==(13,19), 'affine equality')
    require((S,S) not in FITTING and pair(19,S,S)[2:]==(13,19), 'same loss, strict')
    wrong = {0,1,2,3,4}
    require(not free(19,wrong) and len({(2*x-y)%19 for x in wrong for y in wrong})<15,
            'AP-free hypothesis necessary')
    print('Ordered extremal pairs at 19:',len(FITTING))
    for p in (2,3,5,7):
        sets = [set(B) for n in range(p+1) for B in combinations(range(p),n)]
        for A,B in product(sets,repeat=2):
            pair(p,A,B)
        print('All ordered pairs',p,len(sets)**2)
    maxima = {5:2,7:3,11:4,13:4,17:5,19:6,23:6,29:8,31:8}
    for p,expected in maxima.items():
        counts, least = Counter(), {}
        for B in normalized(p):
            value = reflection(p,B)
            n = len(B)
            counts[n] += 1
            least[n] = min(least.get(n,p+1),value)
        require(max(counts)==expected,('cyclic maximum',p))
        if p==19:
            require(counts[6]==5 and least[6]==18,'normalized minimizers')
        print('Normalized',p,'(size, count, minimum)',[(n,counts[n],least[n]) for n in sorted(counts)])
    require(reflection(37,{0,1,3,4,9,10,12,13})==37,'eight')
    print('Literal controls passed.')


if __name__ == '__main__':
    run()
