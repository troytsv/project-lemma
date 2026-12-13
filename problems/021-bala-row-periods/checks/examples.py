"""Integer products for both opening examples, the tables and the local exceptions."""
from math import prod
if not __debug__:
    raise RuntimeError('Assertions required')

def row(t,c,N,n):
    return sum(c**(k+t*k*(k-1)//2)*prod(c**(t*j)-1 for j in range(k+1,n))
               for k in range(n))%N

examples=[
    (2,3,5,0,[1]),(2,3,25,0,[1,11,11,16,6,6,11,6,1,16]),
    (2,3,65,0,[1,11,51]),(1,2,24,2,[1,3,17,15,1,15]),
    (2,2,64,2,[1,5,27,37]),(1,2,4,0,[1,3]),
    (2,2,32,1,[1,5,27]),(10,8,25,0,[1,6,11,16,21]),
    (1,4,5,0,[1,2,4,3]),(1,2,5,0,[1,3,2,3,4,2,3,2])]

for t,c,N,s,expected in examples:
    d=len(expected)-s
    vals=[row(t,c,N,n) for n in range(1,s+2*d+1)]
    assert vals==expected+expected[s:],(t,c,N,vals)
    assert s==0 or vals[s-1]!=vals[s-1+d]
    assert all(vals[s:s+d]!=vals[s+j:s+j+d] for j in range(1,d))

def coefficient(t,c,N,n):
    return ((c**(t*n)-1)%N,c**(n+t*n*(n-1)//2)%N)
def order(x,N):
    return next(j for j in range(1,N+1) if pow(x,j,N)==1)
def period(seq):
    return next(j for j in range(1,len(seq)//2+1) if seq[j:]==seq[:-j])
assert all(row(1,2,4,k)==row(1,2,4,k+2) for k in range(1,6))
assert [coefficient(1,2,4,k) for k in (1,3)]==[(1,2),(3,0)]
assert order(2,5)*order(2**10,5)==8 and row(1,2,5,4)!=row(1,2,5,1)
assert (4**2-2*4+2)%5==0 and order(4-2,5)==order(4,5)*order(4**3,5)==4
pairs=[coefficient(2,3,65,k) for k in range(1,13)]
assert pairs[:4]==[(8,3),(15,16),(13,53),(60,16)]
assert period(pairs)==6 and period([row(2,3,65,k) for k in range(1,13)])==3
assert 13*51+53==716==11*65+1
assert (2**4*(row(2,2,64,2)+1))%64==2**5*(2+1)%64==32
assert (2**4*(row(2,2,32,2)+1))%32==0

print('PASS ten integer examples and the separate coefficients at 4, 5 and 65')
