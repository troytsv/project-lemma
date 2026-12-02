"""Independent checks of a literal open-path obstruction and positive control.

On an induced open path, both interior disjoint neighbours are already
used. Only the two endpoints can be disjoint from additional blocks.
Every remaining six-set has its own nonnegative weight. Its coefficient is
evaluated directly, without assumptions on the remaining cycle structure.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
from time import process_time

HERE = Path(__file__).resolve().parent


def mask(points):
    return sum(1 << p for p in points)


def points(mask):
    return [i for i in range(15) if mask & (1 << i)]


def frequency(blocks, size):
    return Counter(mask(t) for b in blocks for t in combinations(points(b),size))


def exterior(path):
    if len(set(path)) != len(path) or any(type(b) is not int or not 0 < b < 1<<15 or
                                         b.bit_count()!=6 for b in path):
        raise ValueError("expected distinct physical six-sets")
    for (i,a),(j,b) in combinations(enumerate(path),2):
        if (a&b).bit_count() not in ((0,) if j-i==1 else (2,3)):
            raise ValueError("expected an induced path in the disjointness graph")
    counts=frequency(path,3)
    if max(counts.values())>2:
        raise ValueError("path has a triple of multiplicity above two")
    saturated=[t for t,n in counts.items() if n==2]
    allowed=[]
    for pts in combinations(range(15),6):
        b=mask(pts)
        if any((b&c).bit_count() not in (2,3) for c in path[1:-1]):
            continue
        if any((b&c).bit_count() not in (0,2,3) for c in (path[0],path[-1])):
            continue
        if not any(b&t==t for t in saturated):
            allowed.append(b)
    return allowed


def point_words(path):
    classes=defaultdict(list)
    for i in range(15):
        classes[mask(j for j,b in enumerate(path) if b>>i&1)].append(i)
    return classes


def match(reference, path):
    source=point_words(reference)
    for order in (path,path[::-1]):
        target=point_words(order)
        if source.keys()!=target.keys() or any(len(source[k])!=len(target[k]) for k in source):
            continue
        renaming={a:b for k in source for a,b in zip(source[k],target[k])}
        if len(set(renaming.values()))!=15 or [mask(renaming[i] for i in points(q))
                                               for q in reference]!=order:
            raise ValueError("invalid isomorphism")
        return renaming
    raise ValueError("path is not isomorphic to the stored seven-block path")


def evaluate(path, allowed, terms):
    lower=0
    seen=set()
    for q,z in terms:
        if (type(q) is not int or not 0<q<1<<15 or q in seen or
                q.bit_count() not in (1,2,3) or type(z) is not int or not z):
            raise ValueError("invalid physical price term")
        seen.add(q)
        n=sum(b&q==q for b in path)
        size=q.bit_count()
        if size < 3:
            lo=hi={1:14,2:5}[size]-n
        else:
            lo,hi=max(0,1-n),2-n
        lower += z*(lo if z>0 else hi)
    scores=sorted((sum(z for q,z in terms if b&q==q) for b in allowed),reverse=True)
    amount=35-len(path)
    if not 0<amount<=len(scores):
        raise ValueError("cannot allocate the exact residual mass")
    # Unit-capacity columns with integer total mass are maximized by filling
    # the highest-scoring amount columns, even for fractional selections.
    return lower,sum(scores[:amount]),scores[0]


def verify_open_price(ordered_path):
    data=json.loads((HERE/"open_price.json").read_text(encoding="ascii"))
    path=list(ordered_path)
    if len(path)!=7:
        raise ValueError("only the stored seven-block path is certified")
    allowed=exterior(path)
    renaming=match(data["path"],path)
    terms=[(mask(renaming[i] for i in points(q)),z) for q,z in data["terms"]]
    lower,top_upper,max_score=evaluate(path,allowed,terms)
    upper=(35-len(path))*max_score
    if (len(allowed),lower,upper,max_score,top_upper)!=(
            data["pool"],data["lower"],data["upper"],data["max_score"],data["top28_upper"]):
        raise ValueError("replayed score disagrees with the certificate")
    if lower<=upper:
        raise ValueError("price inequality does not separate")
    return {"length":7,"exterior":len(allowed),"terms":len(terms),
            "lower":lower,"upper":upper,"max_score":max_score,"unit_upper":top_upper}


def positive_control(control):
    path=control["path"]
    allowed=set(exterior(path))
    weights={}
    for b,n,d in control["weights"]:
        if b not in allowed or b in weights or not 0<Fraction(n,d)<=1:
            raise ValueError("invalid positive control column")
        weights[b]=Fraction(n,d)
    assert len(path)==6 and sum(weights.values())==29
    for s in (1,2,3):
        for q in map(mask,combinations(range(15),s)):
            r=sum(b&q==q for b in path)+sum(v for b,v in weights.items() if b&q==q)
            assert 1<=r<=2 if s==3 else r=={1:14,2:5}[s]
    for c in path:
        assert sum((b&c).bit_count()==0 for b in path)+sum(
            v for b,v in weights.items() if (b&c).bit_count()==0)==2
        assert sum((b&c).bit_count()==2 for b in path)+sum(
            v for b,v in weights.items() if (b&c).bit_count()==2)==18
    print("Positive six-path fractional control:",len(weights),"nonzero exterior weights.")


def main():
    start=process_time()
    data=json.loads((HERE/"open_price.json").read_text(encoding="ascii"))
    path=data["path"]
    report=verify_open_price(path)
    renaming={i:(2*i+7)%15 for i in range(15)}
    relabelled=[mask(renaming[i] for i in points(q)) for q in reversed(path)]
    assert verify_open_price(relabelled)==report
    lower,upper,_=evaluate(path,exterior(path),[(q,-z) for q,z in data["terms"]])
    assert lower<=upper
    if "control" in data:
        positive_control(data["control"])
    print(report)
    print(f"Relabelling and reversed-price controls passed in {process_time()-start:.6f} CPU seconds.")


if __name__=="__main__":
    main()

