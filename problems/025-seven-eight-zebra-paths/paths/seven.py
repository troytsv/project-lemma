"""Evidence for seven rows. Run with Python 3.10+ next to verify.py and seven.txt."""
from itertools import pairwise, product
from pathlib import Path
from time import process_time
from verify import graph, parts, cell, require, insert

def longest(n):
    return (0,1,1,3,12,29,36,39)[n] if n<8 else 6*n

def edges(n):
    return {v:{w for w in js if w[0]<7} for v,js in graph(n).items() if v[0]<7}

def read():
    data = {}
    for s in Path(__file__).with_name('seven.txt').read_text(encoding='ascii').splitlines():
        n,b,*tokens = s.split()
        n,b = int(n),int(b)
        require(n not in data and (b==0 if n<10 else 3<=b<=n-3), 'cut')
        data[n] = b, list(map(cell,tokens))
    require(sorted(data)==list(range(1,16)), 'seeds')
    return data

def upper(n,G):
    if n<=3:
        require(max(map(len,parts(G,set())),default=0)==longest(n), 'tiny')
    if n==4:
        c = list(parts(G,set()))
        require(sorted(map(len,c))==[7,7,14], 'components')
        require(sum(len(G[v])==1 for v in max(c,key=len))==4, 'leaves')
    if n in (5,7):
        odd = {v for v in G if sum(v)%2}
        core = {(3,1),(3,3)} if n==5 else {(3,3)}
        costly = {v for v in odd if len(G[v])==2 and G[v]&core}
        require(len(costly)==8 and len(odd-costly)==(9 if n==5 else 16), 'bottleneck')
        require(2*(len(odd-costly)+2*len(core)+1)+1==longest(n), 'parity')
    if n>=6:
        cover = {v for v in G if v[0] in (2,3,4)}
        require(len(cover)==3*n and all(G[v]<=cover for v in G.keys()-cover), 'marking')

def path_check(n,p):
    require(len(p)==longest(n) and len(set(p))==len(p), 'size')
    require(all(0<=r<7 and 0<=c<n for r,c in p), 'bound')
    require(all((r-a)**2+(c-d)**2==13 for (r,c),(a,d) in pairwise(p)), 'jump')
    if n>=6 and n!=7:
        # The position follows from the number of marks of the second visit's colour.
        m = [i for i,(v,w) in enumerate(pairwise(p),1) if v[0] in (2,3,4) and w[0] in (2,3,4)]
        second = sum(p[1])%2
        k = sum((r+j)%2==second for r in (2,3,4) for j in range(n))
        require(m==[2*k], 'midpoint')
    if n==7:
        require(sum(p[0])%2 and sum(p[-1])%2 and len(p[1:])==38, 'start parity')

def cuts(p,b):
    crossed = set()
    for v,w in pairwise(p):
        (r,i),(s,j) = sorted([v,w],key=lambda t:t[1])
        if i<b<=j:
            crossed.add((r,i,s,j))
    want = {(r,i,s,i+3) for r,s in ((0,2),(2,0),(1,3),(3,1),(4,6),(6,4)) for i in range(b-3,b)}
    require(crossed==want, 'cut signature')

def vary(p,b,q,mask):
    return [(5 if r==1 and b<=j<b+6*q and (mask>>(j-b))&1 else r,j) for r,j in p]

def check_choices(n,p,b,q):
    for c in range(b,b+6*q):
        require((5,c) not in p and (1,c) in p, 'occupancy')
        i=p.index((1,c))
        require(0<i<len(p)-1 and p[i-1][0]==3==p[i+1][0], 'free choice')
    for mask in (0,1,(1<<(6*q))-1, int('01'*(3*q),2)):
        path_check(n,vary(p,b,q,mask))

def main():
    start=process_time()
    data=read()
    upper(0,{})
    for n,(b,p) in data.items():
        print(n,len(p),'cut',b or '-')
        for q in range(21 if b else 1):
            w=n+6*q
            upper(w,edges(w))
            path_check(w,p)
            path_check(w,p[::-1])
            if b:
                cuts(p,b)
                if q:
                    check_choices(w,p,b,q)
                if q==1:
                    paths=[vary(p,b,1,m) for m in range(64)]
                    for x in paths:
                        path_check(w,x)
                    require(len(set(map(frozenset,paths)))==64, 'distinct supports')
                if q<20:
                    p=insert(p,b)
    b,p=data[10]
    for test in (lambda:cuts(p,b+1),lambda:path_check(10,p[1:]+p[1:2]),
                 lambda:path_check(10,p[:1]+p[2:3]+p[1:2]+p[3:])):
        try:
            test()
        except ValueError:
            continue
        raise AssertionError('bad control accepted')
    print('PASS: widths 0..135, both directions, all 384 single-block choices, 3 mutations rejected.')
    print('CPU seconds',round(process_time()-start,4))

if __name__=='__main__':
    main()
