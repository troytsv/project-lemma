"""Exact rank checks for the extremal component pattern and a connected control."""
from fractions import Fraction

def rank(rows):
    a=[list(map(Fraction,row)) for row in rows]
    k=0
    for j in range(len(a[0])):
        pivot=next((i for i in range(k,len(a)) if a[i][j]),None)
        if pivot is None:continue
        a[k],a[pivot]=a[pivot],a[k]
        for i in range(k+1,len(a)):
            q=a[i][j]/a[k][j]
            if q:a[i]=[x-q*y for x,y in zip(a[i],a[k])]
        k+=1
    return k

for cycle in (4,20):
    gram=[[4 if i==j else 1 for j in range(20)] for i in range(20)]
    for start in range(0,20,cycle):
        for step in range(cycle):
            a,b=start+step,start+(step+1)%cycle
            gram[a][b]=gram[b][a]=1+(1+step%2)
    augmented=[row+[4] for row in gram]+[[4]*20+[15]]
    pair=rank(gram),rank(augmented)
    print("cycle length",cycle,"low and augmented ranks",pair)
    assert pair==((15,16) if cycle==4 else (19,20))
