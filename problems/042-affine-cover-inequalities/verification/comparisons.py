"""Integer claim and comparator checks, no floating point, no third-party imports."""
from fractions import Fraction as Q
from math import ceil
from itertools import combinations

if not __debug__:
    raise RuntimeError("assertions must be enabled")

def lift(v,k,m,d):
    for j in range(1,d+1):
        n,u=v+j,k+j
        m=(n*m-1)//u + 1
    return m

def reverse(v,k,m,d):
    for j in range(d):
        m=m*(k-j)//(v-j)
    return m

def coefficient(r):
    f,b=Q(12,7),Q(4,21)
    for i in range(5,r+1):
        b=(i-f)/(i*i-i+1)
        f+=b
    assert b>0 and f-r*b==r-r*r*b
    return (f-r*b,b)

def line(v,k,t,r):
    a,b=coefficient(r)
    return (t+1-a*Q(v,v-k))/b

def test(v,k,t,r,D,z,d,expect):
    h=v-k
    p=4*D//21
    for n in range(4,r):
        p=(D+n*(n-1)*p)//(n*(n+1)+1)
    a,b=coefficient(r)
    assert Q(p,D)<=b
    fraction=line(v,k,t,r)
    def margin(m):
        assert m*h<=r*r*v
        return ((t+1)*h-r*v)*D+(r*r*v-m*h)*p
    assert margin(z-1)>0>=margin(z) and z-1<fraction<=z
    assert lift(v,k,z,d)==expect
    assert reverse(v+d,k+d,expect-1,d)==z-1
    assert reverse(v+d,k+d,expect,d)==z
    print('seed',v,k,t,'r',r,'p',p,'D',D,'seed',z,'adjacent margins',margin(z-1),margin(z),'lift',d,expect)
    if r==52:
        assert 1022089863<10**6*fraction<1022089864
        assert ceil(Q(z)*Q(v+d,k+d)**d) < expect
    return margin(z)

def table(t):
    """Apply each rule from bottom to top, with a separate ceiling at every point link."""
    plain=cm=mixed=four=1
    for j in range(1,t+1):
        n=2000-t+j
        pt=lambda m: (n*m+n-101)//(n-100)
        uniform=ceil(Q(150*(j+1)-n,50))
        # The split uses the cited degree-three statement only in its second branch.
        split=min(mixed+4,ceil(6*(j+1-Q(n,100))))
        plain=pt(plain)
        cm=max(pt(cm),uniform)
        mixed=max(pt(mixed),uniform,split)
        four=max(pt(four),ceil(line(n,n-100,j,4)))
    return plain,cm,mixed,four

def c(n,d): return -(-n//d)
def certificate(t,start,end,x,goal):
    # Intermediate CM seed x, then the degree-three alternative, then point links.
    n=2000-t+start
    assert 50*(x-1)<150*(start+1)-n<=50*x
    levels=[x]
    for j in range(start+1,end+1):
        n+=1
        assert 100*(x+3)<600*(j+1)-6*n  # rules out fewer than x+4 at degree <=3
        x+=4
        levels.append(x)
    stop=x
    for j in range(end+1,t+1):
        n+=1
        x=c(n*x,n-100)
        levels.append(x)
    assert n==2000 and x==goal
    back=goal-1
    for j in range(t,end,-1):
        back=back*(n-100)//n
        n-=1
    assert back==stop-1
    assert x==table(t)[2]
    print('certificate',t,levels[0],'to',stop,'to',goal,'reversing one less permits',back)
    print('all levels',start,'to',t,levels)

certificate(37,25,35,39,89)
certificate(100,24,34,37,2692)

assert test(13,9,4,4,21,10,0,10)==0
assert test(13,9,4,4,10**12,10,0,10)==-32
for t,z,d in [(24,32,21),(26,42,21),(37,100,21)]:
    test(2000,1900,t,4,d,z,0,z)
test(2000,1900,37,5,147,104,0,104)
test(2000,1900,37,6,10**12,105,0,105)
test(1975,1875,75,52,10**12,1023,25,3744)
test(1934,1834,34,4,21,88,66,3063)
test(2000,1900,100,182,10**12,3630,0,3630)
for t,row in {24:(31,35,35,32),26:(35,42,42,42),37:(69,82,89,100),
              100:(2133,2511,2692,3063)}.items():
    assert table(t)==row
    print(t,'point, CM, split, fourth:',*row)
for r in range(5,8):
    a,b=coefficient(r)
    u,v=coefficient(r-1)
    assert v>b and a+(r-1)*b==u+(r-1)*v
    assert a+(r-2)*b>u+(r-2)*v and a+r*b<u+r*v
print("PASS exact rational lines and all integer certificates")
def literal(n,k,t,omitted):
    V=set(range(n))
    assert all(e<=V and len(e)==n-k for e in omitted)
    assert all(any(e.isdisjoint(G) for e in omitted) for G in combinations(V,t))
    return max(sum(x in e for e in omitted) for x in V)
assert literal(8,6,2,[{0,1},{2,3},{4,5}])==1
assert c(7,5)+4==6>3
U=set(range(7))
a=[U-{i,(i+1)%7,(i+3)%7} for i in range(7)]
a.extend(set(range(7,13))-{7+2*i,8+2*i} for i in range(3))
assert literal(13,9,4,a)==4
assert c(6*(5*4-13),4)==11>10
print('PASS both branches needed. Wrong max or uniform use of West rejects an actual cover.')
