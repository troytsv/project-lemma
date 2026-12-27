"""Fixed direct checks on original finite sums. No search over candidates."""
from collections import Counter
from itertools import product


def require(cond,data):
    if not cond:
        raise ValueError(data)


def test(name,mod,S,T,t,a,b,fail,histogram,centers):
    G = set(product(*(range(k) for k in mod)))
    zero = tuple(0 for _ in mod)

    def add(*args):
        return tuple(sum(u[i] for u in args)%m for i,m in enumerate(mod))

    def neg(u):
        return tuple((-v)%m for v,m in zip(u,mod))

    def free(U):
        return all(x == y == z or add(x,z) != add(y,y) for x,y,z in product(U,repeat=3))

    require(S<=G and T<=G and {a,b,t}<=G and len(T)==4, name)
    require(T == {t,add(t,a),add(t,b),add(t,a,b)}, name)
    require(zero not in {a,b} and a!=b and a!=neg(b),name)
    counts = Counter(add(x,y) for x in S for y in T)
    require(sum(counts.values())==4*len(S), name)
    hist = Counter(counts[x] for x in G)
    require(hist==histogram,(name,hist,histogram))
    parity = True
    for x in G:
        square = (x in S, add(x,a) in S, add(x,b) in S, add(x,a,b) in S)
        bits = ((square[0] == square[1]) == (square[2] == square[3]))
        actual = counts[add(x,t,a,b)]
        require(actual == sum(square) and bits == (actual%2==0), (name,x,actual,square))
        parity &= bits
    checks = dict(row=free(S), shifts=free(T), live=bool(S), a2=add(a,a)!=zero,
                  b2=add(b,b)!=zero, even=parity, double=len(counts)==2*len(S),
                  a3=add(a,a,a)==zero, b3=add(b,b,b)==zero)
    require({key for key,ok in checks.items() if not ok}==fail,(name,checks))
    # Compare the nine offsets to the actual generated subgroup when the orders hold.
    if checks["a3"] and checks["b3"]:
        H = {zero}
        while True:
            step = H | {add(y,z) for y in H for z in (a,b)}
            if step == H:
                break
            H = step
        require(len(H)==9 and H=={add(i,j) for i in (zero,a,neg(a)) for j in (zero,b,neg(b))}, name)
        arms = {a,neg(a),b,neg(b)}
        found = set()
        for x in S:
            full = {add(x,h) for h in H}
            matches = {z for z in full if S&full=={add(z,v) for v in arms}}
            require(len(matches) == int(bool(centers)),(name,x,matches))
            found.update(matches)
        require(found==centers,(name,found,centers))
        if found:
            # A separately specified missing label in each translated layer.
            missing = {add(z,t,neg(a),neg(b)) for z in found}
            layers = {add(z,t,h) for z in found for h in H}
            require(set(counts)==layers-missing,(name,missing))
    else:
        require(centers is None,name)
    print(name, "rows",len(S),"outputs",len(counts),"multiplicity histogram",dict(sorted(hist.items())),
          "failures",sorted(fail),"centers",sorted(centers) if centers is not None else "no plane")


if __name__ == "__main__":
    for first,second,side in [(1,2,"b2"),(2,1,"a2")]:
        test("missing-"+side,(4,),{(0,),(1,)},{(0,),(1,),(2,),(3,)},(0,),(first,),(second,),
             {"shifts",side,"a3","b3"},{2:4},None)
    line = {(0,0),(1,0),(2,0)}
    P = {(0,0),(1,0),(0,1),(1,1)}
    test("row-line",(3,4),line,P,(0,0),(1,0),(0,1),{"row","b3"},{0:6,2:6},None)
    test("empty",(3,4),set(),P,(0,0),(1,0),(0,1),{"live","b3"},{0:12},None)
    C = {(2,1,1),(0,1,1),(1,2,1),(1,0,1)}
    T = {(1,1,1),(2,1,1),(1,2,1),(2,2,1)}
    data = (T,(1,1,1),(1,0,0),(0,1,0))
    test("translated",(3,3,2),C,*data,set(),{0:10,2:8},{(1,1,1)})
    test("one-arm-moved",(3,3,2),C^{(2,1,1),(2,1,0)},*data,{"even","double"},
         {0:6,1:8,2:4},set())
    test("two-centers",(3,3,6),
         {(1,1,0),(2,2,0),(1,2,0),(2,1,0),(0,2,1),(1,0,1),(0,0,1),(1,2,1)},
         {(1,0,2),(2,1,2),(2,2,2),(0,0,2)},(1,0,2),(1,1,0),(1,2,0),set(),
         {0:38,2:16},{(0,0,0),(2,1,1)})
    print("PASS 7 physical checks")
