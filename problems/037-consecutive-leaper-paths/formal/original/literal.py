"""Standalone literal-board reader. No generator, graph, axes or lemma imported.
Input is a rectangular board and an ordered list of zero-based row-column pairs.
Counts and comparisons are in one-based column-major cell numbers.
"""
def read(r,n,coords,closed=False,transpose=False):
    h=3*r+1
    height,width=(n,h) if transpose else (h,n)
    cells=bytearray(1+height*width)
    labels=[]
    for i,(y,x) in enumerate(coords):
        if type(x) is not int or type(y) is not int or not(0<=y<height and 0<=x<width):
            raise ValueError('range',i,y,x)
        z=height*x+y+1
        if cells[z]:raise ValueError('repeat',i,z)
        cells[z]=1
        labels.append(z)
    size=sum(cells)
    if size<1+2*int(closed):raise ValueError('short')
    def at(tag):
        x,y=divmod(tag-1,height)
        return (x,y) if transpose else (y,x)
    def band(y):return r<=y<2*r+1
    bits=[band(at(z)[0]) for z in labels]
    mid=[]
    for idx in range(int(not closed),size):
        i,j=at(labels[idx-1])
        k,l=at(labels[idx])
        d,e=abs(k-i),abs(j-l)
        if d+e!=2*r+1 or d*e!=r*(r+1):raise ValueError('move',idx,i,j,k,l)
        if not (bits[idx] or bits[idx-1]):raise ValueError('uncovered')
        if bits[idx] and bits[idx-1]:
            if {i,k}!={r,2*r} or e!=r+1:raise ValueError('spurious')
            mid.append(idx)
    assert size==len(coords)==2*sum(bits)-len(mid)+(0 if closed else 1-bits[0]-bits[-1])
    if sum(bits)==n*(r+1):
        assert len(mid)>=1+int(closed)
        if len(mid)==1 and not closed and not(bits[0] or bits[-1]):
            m=n*(r+1)
            assert sorted((mid[0],size-mid[0]))==[m-m%2,m+m%2]
    return labels,mid,cells

def test(r,n,coords,closed,kind):
    H=3*r+1
    labels,mid,cells=read(r,n,coords,closed)
    loss=2*(r+1)*n-len(labels)
    if kind=='wide':
        assert loss==2*int(closed) and len(mid)==1+int(closed)
        assert all(cells[y+x*H+1] for x in range(n) for y in range(r,2*r+1))
    if kind=='near':
        assert 2<=loss<=32*r and closed and len(mid)==2
    if kind=='square':
        assert n==H
        b=r+1
        counts=[0]*3
        runs=0
        for t,z in enumerate(labels):
            x,y=divmod(z-1,H)
            both=int(r<=x<=2*r)+int(r<=y<=2*r)
            counts[both]+=1
            if both==2:
                xx,yy=divmod(labels[t-1]-1,H)
                if 1==(r<=xx<=2*r)+(r<=yy<=2*r) or (t==1 and not closed):runs+=1
        expected_runs=b if r%2 else 2*r+1
        assert runs==expected_runs
        assert counts==[b*b-runs+2*(not closed),4*r*b-int(closed and r%2==0),b*b],counts
        assert loss==(r-1+2*closed if r%2 else 2*r-1+3*closed)
    return labels,mid,cells

def negative(r,n,coords,closed,seen):
    def reject(P,why):
        try:read(r,n,P,closed)
        except ValueError as ex:
            assert ex.args[0]==why,ex
            seen[why]+=1
        else:raise AssertionError('accepted '+why)
    reject(coords[:-1]+[coords[0]],'repeat')
    reject(coords[:-1]+[(3*r+1,0)],'range')
    reject([(-1,n-1)]+coords[1:],'range')
    reject(coords[:2]+coords[3:],'move')
    if closed:reject(coords[:-1],'move')
    # Removing a single vertex creates a same-checker pair.
