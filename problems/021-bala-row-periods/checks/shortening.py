"""Compute order and actual output rows from a different recurrence, with separate checks on independent bases."""
from math import prod
if not __debug__: raise RuntimeError("This test must use assertions")
def word(t,c,P):
    # The multiplier and scalar return together. Require the output to close too.
    state=(1,pow(c,t,P),c%P)
    y,b,w=state
    ys=[]; coeff=[]
    for n in range(1,2*P+1):
        ys.append(y)
        coeff.append((b-1,w))
        y,b,w=((b-1)*y+w)%P,b*pow(c,t,P)%P,w*c*b%P
        if (b,w)==state[1:]:
            assert y==state[0]
            break
    else: raise AssertionError('cycle overflow')
    def least(v):
        return next(i for i in range(1,len(v)+1) if len(v)%i==0 and v[:i]*(len(v)//i)==v)
    return least(ys), least(coeff)
def lift(c,p,P):
    return (c-((p-1)//2)*(c-1)*(c*c-2*c+2))%(P*p)
def term(P,b,c,n):
    return sum(pow(c,k,P)*pow(b,k*(k-1)//2,P)*
               prod(pow(b,i,P)-1 for i in range(k+1,n)) for k in range(n))%P

assert [term(79,39,58,i) for i in range(1,6)]==[1,17,63,40,40]
assert [term(79,39,58,i) for i in range(110,115)]==[1,17,63,40,0]
assert all(pow(58,i,79)!=39 for i in range(1,79))
assert [term(29,pow(18,14,29),18,i) for i in range(1,8)]==[1,16,24,7,25,23,20]
assert word(14,13,29)==(14,14)
assert word(30,3,5)==(1,2)
assert word(30,8,25)==(5,10)
assert word(30,258,1321)==(15,30)
assert word(406,801,841)==(203,406)
assert word(14,801,841)==(406,406)
assert lift(18,29,29)==801

for p,t,c,levels in [(5,2,3,5),(29,14,18,2),(109,18,77,2)]:
    P=p
    for a in range(1,levels+1):
        d,e=word(t,c,P)
        assert (e==2*d and d%2 and t%(4*d)==2*d)
        assert pow(-4,d,P)==1 and all(pow(-4,k,P)!=1 for k in range(1,d))
        print(p,a,P,t,c,d,e)
        if a<levels:
            y=lift(c,p,P)
            assert y%P==c and (y*y-2*y+2)%(P*p)==0
            for i in range(p):
                x=c+i*P
                assert (x==y)==((x*x-2*x+2)%(P*p)==0)
            if p==29:
                # Only one lift shortens. Holding either coordinate at its old value fails.
                assert word(t,y,P*p)==(t*p,t*p)
                for i in range(p):
                    z=c+i*P
                    u,v=word(t*p,z,P*p)
                    assert (u<v)==(z==y)
                print('all base lifts and wrong spacing tested')
            P,t,c=P*p,t*p,y
print('Verified the four comparisons, spacing 30 examples and all three towers.')
