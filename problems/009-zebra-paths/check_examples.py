"""Replay every path and weighted cut certificate from its literal data."""
import itertools
import json
from pathlib import Path


def check(row):
    h,w=row["height"],row["width"]
    size=h*w
    points=[divmod(i,w) for i in range(size)]
    def legal(a,b):
        r,s=points[a]
        u,v=points[b]
        return (r-u)**2+(s-v)**2==13
    path=row["path"]
    if len(set(path))!=len(path) or not all(0<=v<size for v in path):
        raise ValueError("The path repeats or leaves the board.")
    if not all(legal(a,b) for a,b in zip(path,path[1:])):
        raise ValueError("A path step is illegal.")
    edges=[(a,b) for a,b in itertools.combinations(range(size),2) if legal(a,b)]
    edges.extend((i,size) for i in range(size))
    assignments=row["assignment"]
    omissions=[None] if len(path)+1==size else list(range(size))
    if len(path)+1 not in (size,size-1) or len(assignments)!=len(omissions):
        raise ValueError("The omitted-square coverage is incomplete.")
    margins=[]
    for om,idx in zip(omissions,assignments):
        certificate=row["certificates"][idx]
        y=certificate["potentials"]
        used=set(range(size+1))-{om}
        cuts=[(int(z),set(side)) for z,side in certificate["cuts"]]
        if len(y)!=size+1 or any(z<=0 or not (u&used) or not (used-u) for z,u in cuts):
            raise ValueError("Invalid cut or vertex weights.")
        demand=2*(sum(y[v] for v in used)+sum(z for z,_ in cuts))
        capacity=sum(max(0,y[a]+y[b]+sum(z for z,u in cuts if (a in u)!=(b in u)))
                     for a,b in edges if a in used and b in used)
        if demand<=capacity:
            raise ValueError("Certificate does not exclude the proposed longer path.")
        margins.append(demand-capacity)
    print(f"PASS {h}x{w}: {len(path)} distinct squares, {len(row['certificates'])} certificate(s), "
          f"{len(margins)} required cases, minimum integer margin {min(margins)}")


if __name__=="__main__":
    for board in json.loads((Path(__file__).parent/"solution"/"certificates.json").read_text()):
        check(board)
