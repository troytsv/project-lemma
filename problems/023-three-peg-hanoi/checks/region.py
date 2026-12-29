"""Generate a sufficient strategy region from the archived small-game graph.
Deletion only compresses the proposed region. Lean checks closure independently.
"""
import sys
import json
from pathlib import Path
root=Path(__file__).resolve().parent
D=json.loads((root/'states.json').read_bytes())['5']
A=json.loads((root/'audit.json').read_bytes())['arrivals']
goals=[(s,b) for s in ['11111/0/0']+A for b in [0,1]]
nodes=[(s,b) for s in D for b in (0,1) if D[s][0]!=('L' if b else 'W')]
children={(s,b):[(k,1-b) for k in D[s][2]] for s,b in nodes}
parents={z:[] for z in nodes}
for z in nodes:
    for w in children[z]:
        if w in parents:parents[w].append(z)
def shrink(seq):
    kept=set(nodes)
    for z in seq:
        if z not in kept: continue
        pending=[z];bad={z}
        for w in pending:
            for u in parents[w]:
                if u in bad or u not in kept: continue
                if u[1] and any(v in kept and v not in bad for v in children[u]): continue
                bad.add(u); pending.append(u)
        if not bad.intersection(goals): kept-=bad
    assert all((any if z[1] else all)(w in kept for w in children[z]) for z in kept)
    return kept

def emit(name,text):
    path=root.parent/'formal'/(name+'.lean')
    raw=(text.strip()+'\n').encode()
    if len(sys.argv)>1 and sys.argv[1]=='--write':
        with path.open('xb') as f:
            f.write(raw)
    else:
        assert path.read_bytes()==raw

kept=sorted(shrink(sorted(nodes,key=lambda z:D[z[0]][0]=='D')))
id_of={z:j for j,z in enumerate(kept)}
states=sorted({s for s,b in kept})
def name(s):
    return 'b'+str(states.index(s))
def view(s):
    if s=='11111/0/0':
        return 'view (opening 5)'
    p,k,h=s.split('/')
    last=int(k)-1
    prior=int(h) ^ (1<<(int(p[last])-1))
    cells=' '.join(str(int(x)-1) for x in p)
    return f'Sample.fromDigits {cells} {last} {prior}'

def tree(left,right,depth):
    if right-left==1:
        z=kept[left]
        ns=[id_of[v] for v in children[z] if v in id_of]
        if z[1]: ns=ns[:1]
        return '⟨'+str(bool(z[1])).lower()+', '+name(z[0])+', '+str(ns)+'⟩'
    mid=(left+right)//2
    pad='\n'+'  '*depth
    return (f'if i < {mid} then'+pad+tree(left,mid,depth+1)
            +pad+'else '+tree(mid,right,depth+1))

N=len(kept)
print(N,'obligations',len(states),'views',sum(b for s,b in kept),'chosen replies')
ns='namespace EC5.Cert\n'
end='\nend EC5.Cert\n'
data='import Cover\nimport Sample\n'+ns
data+='\n'.join(f'def {name(s)} : View 5 := {view(s)}' for s in states)
data+='\n\ndef entry (i : Nat) : Record :=\n  '+tree(0,N,2)
data+=f'\n\ndef table : Table := ⟨{N},entry⟩\n'
emit('Region',data+end)

rows='import Region\n'+ns+'set_option maxHeartbeats 6000000\nset_option maxRecDepth 16000\n'
intervals=[(i,min(i+40,N)) for i in range(0,N,40)]
for lo,hi in intervals:
    rows+=f'theorem segment{lo} : table.span {lo} {hi} = true := by decide +kernel\n'
rows+='\ntheorem closed : Closed table.region := by\n  apply Table.closed\n  intro i h\n'
rows+=f'  change i < {N} at h\n'
for lo,hi in intervals[:-1]:
    rows+=f'  by_cases t{lo} : i < {hi}\n  · exact Table.from_span segment{lo} i (by omega) t{lo}\n'
rows+=f'  exact Table.from_span segment{intervals[-1][0]} i (by omega) h\n'
rows+='\ndef roots : List Nat := '+str([id_of[z] for z in goals])+'\n'
rows+="""
theorem atStart (b : Bool) : table.region b (view (opening 5)) := by
  have h : ∀ k : Bool, roots.any (table.has k (view (opening 5))) = true := by decide +kernel
  obtain ⟨i,_,p⟩ := List.any_eq_true.mp (h b)
  exact ⟨i,p⟩

theorem atReturn (x y z : Peg) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (b : Bool) : table.region b (arrival x y z) := by
  have h : ∀ a c d : Peg, a ≠ c → a ≠ d → c ≠ d →
      ∀ k : Bool, roots.any (table.has k (arrival a c d)) = true := by decide +kernel
  obtain ⟨i,_,p⟩ := List.any_eq_true.mp (h x y z xy xz yz b)
  exact ⟨i,p⟩

theorem five : Draw true (opening 5) :=
  ⟨guard_lift .initial table.region (atStart true) closed.1 closed.2,
   guard_lift .initial table.region (atStart false) closed.1 closed.2⟩
"""
emit('RegionProof',rows+end)
