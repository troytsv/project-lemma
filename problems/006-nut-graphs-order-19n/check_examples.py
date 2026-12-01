"""Independent adjacency, rank and full-orbit controls for the odd-cycle construction."""
from itertools import combinations
from time import process_time
import json

def check(n):
    points=[(j,t) for j in range(n) for t in range(19)]
    def edge(a,b):
        i,s=a;j,t=b
        if (s<3)!=(t<3):return i==j
        if (i-j)%n not in (1,n-1) or s==t:return False
        if s<3:return True
        return (s-3)//4==(t-3)//4 or (s-3)%4==(t-3)%4
    edges={tuple(sorted(e)) for e in combinations(points,2) if edge(*e)}
    mat=[[int(edge(a,b)) for b in points] for a in points]
    null=[-4 if s<3 else 1 for _,s in points]
    assert all(sum(v*y for v,y in zip(row,null))==0 for row in mat)
    degrees=[sum(r) for r in mat]
    assert set(degrees)=={15,20}
    p=101
    rank=0
    for col in range(len(points)):
        i=next((i for i in range(rank,len(points)) if mat[i][col]),None)
        if i is None:continue
        mat[i],mat[rank]=mat[rank],mat[i]
        row=mat[rank];inv=pow(row[col],-1,p)
        for k in range(rank+1,len(points)):
            d=(mat[k][col]*inv)%p
            if d:mat[k]=[(u-d*v)%p for u,v in zip(mat[k],row)]
        rank+=1
    assert rank==len(points)-1
    perms=[lambda a:((a[0]+1)%n,a[1]),lambda a:((-a[0])%n,a[1])]
    for j in range(2):
        perms.append(lambda a,j=j:(a[0],j+1 if a[1]==j else j if a[1]==j+1 else a[1]))
    for j in range(3):
        def perm(a,j=j):
            i,s=a
            if s<3:return a
            u,v=divmod(s-3,4)
            u=j+1 if u==j else j if u==j+1 else u
            return i,3+4*u+v
        perms.append(perm)
    perms.append(lambda a:(a[0],a[1] if a[1]<3 else 3+4*((a[1]-3)%4)+(a[1]-3)//4))
    def orbits(domain,action):
        todo=set(domain);sizes=[]
        while todo:
            first=todo.pop();seen={first};stack=[first]
            while stack:
                e=stack.pop()
                for f in perms:
                    t=action(f,e)
                    assert t in domain
                    if t not in seen:seen.add(t);todo.remove(t);stack.append(t)
            sizes.append(len(seen))
        return sorted(sizes)
    vs=orbits(set(points),lambda f,v:f(v))
    es=orbits(edges,lambda f,e:tuple(sorted(map(f,e))))
    assert len(vs)==2 and len(es)==3
    return dict(n=n,order=len(points),rank_mod_101=rank,vertex_orbit_sizes=vs,edge_orbit_sizes=es)
if __name__=="__main__":
    start=process_time()
    for n in (3,5,7,9,11):print(json.dumps(check(n)))
    print("CPU seconds",round(process_time()-start,3))
