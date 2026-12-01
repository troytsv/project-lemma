"""Construct undirected Petersen graphs independently and verify actual neighbor ranges."""
import json
from pathlib import Path

data=json.loads((Path(__file__).parent/'solution'/'words.json').read_text())


def proper(n,k,word):
    if len(word)!=2*n or any(a not in (1,2,3) for a in word):
        return False
    edges=set()
    for i in range(n):
        for a,b in [(i,(i+1)%n),(i,i+n),(n+i,n+(i+k)%n)]:
            edges.add(tuple(sorted((a,b))))
    neighbors=[set() for _ in word]
    for a,b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    if len(edges)!=3*n or any(len(s)!=3 for s in neighbors):
        raise ValueError('Unexpected graph degree or edge count')
    gaps=[]
    for adj in neighbors:
        values=[word[v] for v in adj]
        gaps.append(max(values)-min(values))
    return all(gaps[a]!=gaps[b] for a,b in edges)


def main():
    small=0
    extended=0
    for row in data['fixed_steps']:
        k=row['k']
        for n,word in row['words']:
            assert proper(n,k,word[0]+word[1])
            small+=1
        n,word=row['words'][-1]
        assert word[0][:3*k+2]==([1,2]*(2*k+1))[:3*k+2]
        assert word[1][:3*k+2]==[2]*(3*k+2)
        for s in (2,8,28):
            assert proper(n+s,k,[1,2]*(s//2)+word[0]+[2]*s+word[1])
            extended+=1
    for k in range(3,66,2):
        rows=[[row[i//k][(i%k)%2] for i in range(9*k)] for row in data['strip']]
        for s in (0,2,8,28):
            assert proper(9*k+s,k,[1,2]*(s//2)+rows[0]+[2]*s+rows[1])
            extended+=1
    assert not proper(27,3,[1]*54)
    assert not proper(27,3,[5]*54)
    print(f'PASS {small} finite witnesses, {extended} strip or splice instances, two negative controls')


if __name__=='__main__':
    main()
