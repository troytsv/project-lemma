"""Independent exact checks on class data, midranks and the stationary law."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE/"controls"))
import draw

if not __debug__:
    raise RuntimeError("assertions required")


def mean(seq):
    xs=list(seq)
    return sum(xs,Q(0))/len(xs)


def ell(x):
    return (x-Q(1,2))**2+Q(1,4)


def score(x):
    return 1-abs(2*(x%1)-1)


def phases(m):
    return [b for b in product(range(m),repeat=2) if gcd(m,*b)==1]


def raw(m,p,b,a,s):
    return score(Q(s,p)+Q((a[0]*b[0]+a[1]*b[1])%m,m))


def grid():
    count=0
    for p,x in product((2,3,5,7,11,17),(Q(0),Q(1,2),Q(-1,3),Q(2,5),Q(3,7))):
        y=[score(x+Q(s,p)) for s in range(p)]
        assert max(Counter(y).values())<=2
        anchors=sorted(set(y)|{Q(0),Q(1)})
        for t in anchors+[(a+b)/2 for a,b in zip(anchors,anchors[1:])]:
            assert abs(sum(((x+Q(j,p))%1)<t for j in range(p))-p*t)<=1
            assert abs(sum(v<=t for v in y)-p*t)<=3
            assert abs(sum(v<=t for v in y[1:])-(p-1)*t)<=4
            count+=1
    return count


def order(keys):
    freq=Counter(keys.values())
    seen=0
    mid={}
    for v,n in sorted(freq.items()):
        mid[v]=Q(2*seen+n,2*len(keys))
        seen+=n
    return {s:mid[v] for s,v in keys.items()}


def pooled(keys):
    M=len(keys)
    e=mean(ell(t)-Q(1,3) for t in order(keys).values())
    assert e==-Q(sum(n**3 for n in Counter(keys.values()).values()),12*M**3)
    return e


def projection(neg):
    return [[Q((a==c)+(a==neg[c]),2)-Q(1,len(neg))
             for c in range(len(neg))] for a in range(len(neg))]


def signals(neg):
    R=len(neg)
    P=projection(neg)
    J=isqrt(R-1)+1
    assert (J-1)**2<R<=J**2
    k=4*J**2
    knots=[Q(j,k) for j in range(k+1)]
    G=[[sum((J*P[a][i] for i in range(R) if j==2*i+1 or k-j==2*i+1),Q(0))
        for j in range(k+1)] for a in range(R)]
    H=[0,4,0,-4,0]
    # Endpoint integration of products of linear interpolants, no interior nodes.
    def exact(f,g):
        return Q(1,6*(len(f)-1))*sum(
            2*a*c+2*b*d+a*d+b*c for a,b,c,d in zip(f,f[1:],g,g[1:]))
    assert exact(H,[Q(2-j,2) for j in range(5)])==1
    for a in range(R):
        assert G[neg[a]]==G[a] and G[a][0]==G[a][-1]==0
        assert exact(G[a],[1-2*t for t in knots])==0
        for c in range(R):
            assert P[a][c]==P[c][a] and abs(P[a][c])<=1
            assert exact(G[a],G[c])==P[a][c]/3
        assert sum(P[a])==0
    assert all(sum(row)==0 for row in zip(*G))
    if R==1 or neg==[1,0]:
        assert not any(any(row) for row in G)
    K,N=8*R*J**3,15*R
    cutoff=(2*(K+32*N))**2
    for d in (cutoff,cutoff+1):
        ep=Q(1,isqrt(d-1)+1)
        assert 0<ep<=1 and Q(1,d)<=ep and 0<=Q(1,d)-ep**2<=2*ep/d
        for r,a,j,sgn in product(range(R),range(R),range(k),(-1,1)):
            h=sgn*N*P[r][a]
            slope=1+ep*k*(G[a][j+1]-G[a][j])+h*16*[1,-1,-1,1][4*j//k]/d
            assert Q(1,2)<=slope<=2
    return cutoff


def solve(A,b):
    n=len(A)
    D=[list(row)+[v] for row,v in zip(A,b)]
    for i in range(n):
        k=next(k for k in range(i,n) if D[k][i])
        D[k],D[i]=D[i],D[k]
        p=D[i][i]
        D[i]=[x/p for x in D[i]]
        for r in range(n):
            if r!=i:
                D[r]=[x-D[r][i]*y for x,y in zip(D[r],D[i])]
    return [row[-1] for row in D]


def check_law(neg,N,Y,C):
    R=len(neg)
    P=projection(neg)
    I=list(product(range(R),(-1,1)))
    n=len(I)
    probes=[[s*N*x for x in P[a]] for a,s in I]
    rem=[[y-h for y,h in zip(v,row)] for v,row in zip(Y,probes)]
    assert N>=R*C and N>0 and max(abs(r) for row in rem for r in row)<=C
    matrix=[[(Q(1,R)-s*r[a]/N)/2 for a,s in I] for r in rem]
    assert all(sum(row)==1 and min(row)>0 for row in matrix)
    A=[[matrix[i][j]-(i==j) for i in range(n)] for j in range(n-1)]+[[Q(1)]*n]
    w=solve(A,[Q(0)]*(n-1)+[Q(1)])
    assert all(isinstance(x,Q) and x>0 for x in w) and sum(w)==1
    assert [sum(x*r for x,r in zip(w,col)) for col in zip(*matrix)]==w
    out=[sum(x*y for x,y in zip(w,col)) for col in zip(*Y)]
    assert all(sum(x*y for x,y in zip(row,out))==0 for row in P)
    return w,out


def inverse(F,u):
    for (x,y),(xx,yy) in zip(F,F[1:]):
        if y<=u<=yy:
            return x+(xx-x)*(u-y)/(yy-y)
    raise AssertionError(u)


def integral_control(M,p):
    values=[[M[a,s] for s in range(1,p)] for a in range(len(M)//(p-1))]
    for X,Y in product(values,repeat=2):
        cuts=sorted(set([Q(0),Q(1),*X,*Y]))
        linear=Q(0)
        pair=Q(0)
        for u,v in zip(cuts,cuts[1:]):
            C=Q(sum(x<=u for x in X),len(X))
            D=Q(sum(y<=u for y in Y),len(Y))
            def integral(t):
                return C*(t-t*t) - t*t/2 + 2*t**3/3
            linear+=integral(v)-integral(u)
            pair+=(v-u)*(C+D-2*C*D)
        assert linear==mean(ell(x)-Q(1,3) for x in X)
        assert pair==mean(abs(x-y) for x,y in product(X,Y))


def physical_hull():
    # Two repeated zero phases. This tests the finite hull lemma at tiny width
    # with balanced inputs, not the large-width sufficient cutoff for canonical tents.
    m,p=2,5
    E=[(0,0),(0,0)]
    d=p-1
    curves=[[(Q(j,4),Q(j,4)+sign*Q(h,32)) for j,h in enumerate([0,4,0,-4,0])]
            for sign in (1,-1)]
    for F in curves:
        assert all(Q(1,2)<=(v-y)/(u-x)<=2 for (x,y),(u,v) in zip(F,F[1:]))
    assert all(a[1]+b[1]==2*a[0] for a,b in zip(*curves))
    Y=[]
    for index,sign in product(range(2),(-1,1)):
        outer=index if sign==1 else 1-index
        e=[]
        for b in phases(m):
            keys={(a,s):inverse(curves[int(a!=outer)],raw(m,p,b,E[a],s))
                  for a in range(2) for s in range(1,p)}
            assert pooled(keys)==-Q(1,192)
            M=order(keys)
            integral_control(M,p)
            yc=[d*mean(ell(M[a,s])-Q(1,3) for s in range(1,p)) for a in range(2)]
            assert yc[outer]==Q(11,48) and yc[1-outer]==-Q(13,48)
            e.append(yc)
            for j in (1,2):
                physical={(a,x):keys[a,(j*x)%p] for a,x in product(range(2),(1,2))}
                assert all(M[a,(j*x)%p]==v for (a,x),v in order(physical).items())
        Y.append(list(map(mean,zip(*e))))
    w,out=check_law([0,1],Q(1,2),Y,Q(1,48))
    assert out==[-Q(1,48)]*2 and mean(out)/d==-Q(1,192)
    assert len(set(w))>1
    return dict(rows=len(phases(m))*2,weights=list(map(str,w)),scaled_costs=list(map(str,out)))


def challenge_probes():
    neg=[0,2,1]
    P=projection(neg)
    Y=[[sgn*5*v+Q((-1)**(a+j)+j,3) for j,v in enumerate(P[a])]
       for a,sgn in product(range(3),(-1,1))]
    w,out=check_law(neg,Q(5),Y,Q(1))
    assert len(set(out))>1  # killing the projection alone need not imply constant coordinates
    assert len(set(w))>1
    assert any(sum(x*y for x,y in zip(row,[mean(col) for col in zip(*Y)]))!=0 for row in P)
    return list(map(str,out))


def shared_product():
    # Independent computation from nonzero-residue pairs, including the diagonal.
    classes=list(product(range(2),repeat=2))+[(0,0)]
    w=[Q(1,3),Q(2,3)]
    rows=[]
    for b in phases(2):
        ranks=[]
        for i in (0,1):
            scores={(a,s):raw(2,5,b,z,s)
                    for a,z in enumerate(classes) for s in range(1,5)}
            if i:
                scores={k:(Q(1,5) if k[0] in (0,4) and v==Q(2,5) else v)
                        for k,v in scores.items()}
            assert abs(pooled(scores))<=Q(1,48)
            M=order(scores)
            integral_control(M,5)
            for j in (1,2):
                half={(a,x):scores[a,(j*x)%5] for a,x in product(range(5),(1,2))}
                assert all(v==M[a,(j*x)%5] for (a,x),v in order(half).items())
            ranks.append(M)
        def mean_gap(i,k,diagonal=False):
            return mean(abs(ranks[i][0,s]-ranks[k][4,t])
                        for s,t in product(range(1,5),repeat=2) if not diagonal or s==t)
        common=sum(w[i]*mean_gap(i,i) for i in range(2))
        split=sum(w[i]*w[k]*mean_gap(i,k) for i,k in product(range(2),repeat=2))
        collapsed=sum(w[i]*mean_gap(i,i,True) for i in range(2))
        assert (common,split,collapsed)==(Q(3,10),Q(19,60),Q(0))
        rows.append([common,split,collapsed])
    return list(map(str,map(mean,zip(*rows))))


def main():
    ties=0
    for n in range(1,6):
        for seq in product(range(3),repeat=n):
            pooled(dict(enumerate(seq)))
            ties+=1
    assert ties==363
    output=dict(folded_cutoffs=grid(),rank_pools=ties,
        cutoffs=[signals(neg) for neg in ([0],[1,0],[0,1],[0,2,1],[0,1,2,3],[0,1,2,3,4],[0,2,1,6,8,7,3,5,4])],
        asymmetric=challenge_probes(),small_law=physical_hull(),physical_draw=draw.check(),
        product_shared_split_same=shared_product())
    print(json.dumps(output,sort_keys=True,indent=2))


if __name__=="__main__":
    main()
