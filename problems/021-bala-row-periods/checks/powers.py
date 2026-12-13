"""Direct modular sums and coefficient pairs at powers of five."""
if not __debug__:
    raise RuntimeError('Assertions required')
earlier=[3,8,58,183,2058,14558,45808,280183]

def f(c):
    return c*c-2*c+2

def pair(c,t,P,n):
    return ((pow(c,t*n,P)-1)%P, pow(c,n+t*(n*(n-1)//2),P))

def literal(c,t,P,n):
    total=0
    for k in range(n):
        term=pow(c,k+t*(k*(k-1)//2),P)
        for j in range(k+1,n):
            term=term*(pow(c,t*j,P)-1)%P
            if term==0:
                break
        total+=term
    return total%P

def least_block(seq,t):
    assert len(seq)==2*t and seq[:t]==seq[t:]
    return next(d for d in range(1,t+1) if seq[d:d+t]==seq[:t])

def cases():
    c=8
    for a in range(1,9):
        P,d,t=5**a,5**(a-1),2*5**(a-1)
        x=c%P
        assert c%25==8 and f(c)%P==0
        assert f(c+f(c))==f(c)*(c*c+1)
        assert x==earlier[a-1] and pow(x,t,P)==P-1
        assert pow(x-2,d,P)==1 and (a==1 or pow(x-2,d//5,P)!=1)
        size=2*t if a<=4 else 7
        rows=[literal(x,t,P,n) for n in range(1,size+1)]
        pairs=[pair(x,t,P,n) for n in range(1,size+1)]
        assert rows==[pow(x-2,n,P) for n in range(size)]
        for n in (1,d+1,t+7,10*t+4):
            assert pair(x,t,P,n)==pair(x,t,P,n+t)
            assert pair(x,t,P,n)!=pair(x,t,P,n+d)
        obs=None
        if a<=4:
            obs=[least_block(rows,t),least_block(pairs,t)]
            assert obs==[d,t]
            assert rows[0]==rows[d] and pairs[0]!=pairs[d]
            if a>1:
                assert rows[d//5]!=rows[0] and rows[d+d//5]!=rows[d]
        yield dict(a=a,P=P,c=x,t=t,observed=obs,rows=rows,pairs=pairs)
        c+=f(c)

data=list(cases())
assert literal(3,2,25,1)!=literal(3,2,25,2)
assert least_block([literal(3,2,25,n) for n in range(1,21)],10)==10

assert sum(len(x['rows']) for x in data)==652
assert [(x['P'],x['c'],x['t'],x['observed']) for x in data[:4]]==[
    (5,3,2,[1,2]), (25,8,10,[5,10]), (125,58,50,[25,50]), (625,183,250,[125,250])]
print('PASS 652 direct sums and pairs, powers 1 to 8, full period comparisons for powers 1 to 4')
