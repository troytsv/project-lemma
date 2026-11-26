"""Integer consequences of a maximum-duplication choice at fixed low population."""
from functools import cache

@cache
def degree_floor(n,t,f):
    # Minimise the sum of squares for at most two or four low points on
    # the named blocks; the other blocks have capacity twelve.
    other=15-t-f
    rest=4*n-2*t-4*f
    if not other or rest>12*other:return None
    q,rem=divmod(rest,other)
    return 4*t+16*f+(other-rem)*q*q+rem*(q+1)**2

@cache
def high_slots(n,x,y):
    # At least ten high vertices per double-single edge and eight per
    # single-single edge. Each high vertex's incident edge counts can be reduced.
    total=10*x
    limit=n-20
    dp={(0,0):0}
    for _ in range(40-n):
        new={}
        for (spent,heavy),score in dp.items():
            for extra in range(limit-spent+1):
                rank=5+extra
                for a in range(min(x,total-heavy,rank-1)+1):
                    b=min(y,rank-1-a,(11*rank-39-9*a)//7)
                    if b>=0:
                        key=spent+extra,heavy+a
                        new[key]=max(new.get(key,-1),score+b)
        dp=new
    return dp.get((limit,total),-1)

def possibilities(n,d):
    pairs=[]
    for x in range(min(d,n-2*d)+1):
        for y in range((n-2*d-x)//2+1):
            if 6300*(2*x+y)+18900*d < 961*n*n-20370*n:continue
            if 90*x+56*y>420-5*n:continue
            feasible=False
            for t in range(x+(x+1)//2,16):
                for f in range(16-t):
                    if x+y and t+f<=x+y:continue
                    if 2*t+4*f<3*x+2*y:continue
                    q=degree_floor(n,t,f)
                    if q is not None and q<=n*n+8*n:feasible=True
            if feasible and high_slots(n,x,y)>=8*y:
                pairs.append((x,y))
    return pairs

if __name__=="__main__":
    for n in range(20,27):
        rows=[(d,possibilities(n,d)) for d in range(5)]
        print(n,[d for d,choices in rows if choices])
    assert not possibilities(25,3) and not any(possibilities(26,d) for d in range(5))
