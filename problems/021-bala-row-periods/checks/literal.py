"""Independent finite sums. Fixed examples and all residues to modulus 16."""
from math import gcd, lcm
import time, sys

def raw(t,c,m,n):
    total, suffix = 0, 1
    for k in range(n-1,-1,-1):
        degree = k*(k+1)//2 if t == 1 else k*k
        total = (total + suffix*pow(c,degree,m)) % m
        suffix = suffix*(pow(c,k if t==1 else 2*k,m)-1) % m
    return total

def expected(t,c,m):
    u = m
    while (g := gcd(u,c)) > 1:
        u //= g
    v = m//u
    h = 1
    while pow(c,h,v):
        h += 1
    dmod = u//5 if t==2 and u%5==0 and u%25 and c%5==3 else u
    d = next(j for j in range(1,dmod+1) if pow(c,j,dmod)==1%dmod)
    if t==1:
        p = d if d%2 else 2*d
        s = 0 if 2*c%v==0 else h-1
    else:
        p = d//2 if d%4==0 else d
        s = 0 if h==1 else 1 if h<=5 else (h-1)//2
    return s,lcm(p,1 if 2%v==0 else 2)

def check(t,c,m):
    # The full c-power sequence repeats after its nonunits vanish.
    # Use a deliberately loose block size unrelated to the predicted order.
    stop = m.bit_length()
    u = m//gcd(pow(c,stop,m),m)
    block = 2*sum(gcd(j,u)==1 for j in range(1,u+1))
    values = [raw(t,c,m,n) for n in range(1,stop+2*block+1)]
    def coeff(n):
        return pow(c,t*n,m),pow(c,n*(n+1)//2 if t==1 else n*n,m)
    # Same output and next coefficients at both endpoints certify the repeated block.
    assert values[stop:stop+block]==values[stop+block:]
    assert coeff(stop+1)==coeff(stop+1+block)
    s,p = expected(t,c,m)
    assert block%p==0 and s<=stop
    seen = []
    for e in range(1,block+1):
        mismatch = max((i+1 for i in range(stop+block) if values[i]!=values[i+e]),default=0)
        works = mismatch<=stop
        assert works==(e%p==0) and (not works or mismatch==s), (t,c,m,e,s,p,mismatch)
        if works:
            seen.append((mismatch,e))
    assert seen and seen[0]==(s,p)
    return dict(t=t,c=c,N=m,discard=s,period=p,rows=len(values),block=block,prefix=values[:10])

if __name__=='__main__':
    if not __debug__:
        sys.exit("Assertions required")
    start = time.process_time()
    fixed = [(2,3,5),(2,3,25),(2,3,65),(2,3,125),(2,3,325),(2,-2,25),
             (2,8,25),(2,18,25),(2,13,25),(2,23,25),(2,3,15),(2,3,45),
             (2,3,75),(2,3,20),(2,3,35),(2,-7,65),(1,3,5),(1,-1,5),
             (1,2,24),(1,2,4),(1,2,8),(1,2,25),(1,-3,27),(1,-6,72),
             (2,2,21),(2,2,32),(2,2,64),(2,2,128),(2,2,256),(2,-2,192),
             (1,2,1024),(2,2,1024),(2,4,1024),(2,4,4096),(2,-3,729),
             (1,0,35),(2,0,35),(1,1,64),(2,-1,64),(1,-1,64),(2,1,64),
             (2,0,1),(1,0,1),(1,3,64),(2,3,64),(1,5,32),(2,5,32)]
    allcases = dict.fromkeys(fixed + [(t,c,m) for t in (1,2) for m in range(1,17) for c in range(m)])
    results = {k:check(*k) for k in allcases}
    controls = [((2,3,5),(0,2)),((2,3,65),(0,6)),((2,3,25),(0,1)),
                ((1,2,24),(1,4)),((2,2,64),(1,2)),((1,2,4),(1,2)),
                ((1,2,7),(0,6)),((2,2,5),(0,4)),((2,0,1),(0,2))]
    for key,wrong in controls:
        r = results[key]
        assert (r['discard'],r['period'])!=wrong
    for t in (1,2):
        assert [raw(t,2,1000000,n) for n in range(1,5)] == ([1,3,17,183] if t==1 else [1,5,91,6245])
    report = dict(cases=len(results),rows=sum(r['rows'] for r in results.values()),
        shifts=sum(r['block'] for r in results.values()),rejected=controls,cpu_s=time.process_time()-start)
    assert (report['cases'],report['rows'],report['shifts'])==(312,10304,4490)
    print('PASS',report)
