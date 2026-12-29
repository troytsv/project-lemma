"""Generate six reachability paths and a local five-disk sample. No full Lean table."""
from pathlib import Path
from itertools import permutations
import json
import sys
root = Path(__file__).resolve().parent
D=json.loads((root/'states.json').read_bytes())['5']
start='11111/0/0'
land={}
for a,b,c in permutations(range(1,4)):
    land[str(a)*4+str(b)+'/5/'+str((1<<(c-1))+(1<<(b-1)))]=(a-1,b-1,c-1)
pred=[s for s in D if any(t in land for t in D[s][2])]
roots=[start]+list(land)+pred
assert len(roots)==19 and sum(len(D[s][2]) for s in roots)==38
keys=sorted(set(roots).union(*(D[s][2] for s in roots)))
assert all(D[s][0]=='D' for s in keys)
def name(s):
    return 'v'+str(keys.index(s))
def view(s):
    if s==start:
        return 'view (opening 5)'
    if s in land:
        return 'arrival '+' '.join(map(str,land[s]))
    p,k,h=s.split('/')
    last=int(k)-1
    previous=int(h) ^ (1<<(int(p[last])-1))
    cells=' '.join(str(int(x)-1) for x in p)
    return f'fromDigits {cells} {last} {previous}'
def dst(s):
    return '['+', '.join(map(name,D[s][2]))+']'
def dist(s):
    return 'route'+name(s)
paths={start:[]}
queue=[start]
for s in queue:
    for t in D[s][2]:
        if t in paths:
            continue
        i,=[j for j in range(5) if t[j]!=s[j]]
        paths[t]=paths[s]+[f'({i},{int(t[i])-1})']
        queue.append(t)
def write(n,s):
    path=root.parent/'formal'/(n+'.lean')
    data=(s.strip()+'\n').encode()
    if len(sys.argv)>1 and sys.argv[1]=='--write':
        with path.open('xb') as f:
            f.write(data)
    else:
        assert path.read_bytes()==data
def code_lines(s):
    return '\n'.join(s)
source="""import Landing
namespace EC5.Sample
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def fromDigits (a b c d e : Peg) (last : Fin 5) (before : Nat) : View 5 :=
  ⟨fun i => if i.val = 0 then a else if i.val = 1 then b else
    if i.val = 2 then c else if i.val = 3 then d else e,
   some last, fun p => ((before / 2^p.val) % 2 == 1), true⟩

"""
source+=code_lines(f'def {name(s)} : View 5 := {view(s)}' for s in keys)
source+='\n\ndef sampled : List (View 5 × List (View 5)) := [\n  '
source+=',\n  '.join(f'({name(s)}, {dst(s)})' for s in roots)+']\n'
source+="""
theorem checked : sampled.all (fun t => row t.1 t.2) = true := by decide +kernel

theorem covers : ∀ x y z : Peg, x ≠ y → x ≠ z → y ≠ z →
    sampled.any (fun t => same t.1 (arrival x y z)) = true := by decide +kernel

theorem landing_row (x y z : Peg) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    ∃ dst, (arrival x y z,dst) ∈ sampled ∧ row (arrival x y z) dst = true := by
  obtain ⟨⟨v,dst⟩,mem,eq⟩ := List.any_eq_true.mp (covers x y z a b c)
  change same v (arrival x y z) = true at eq
  obtain rfl := (same_iff _ _).mp eq
  exact ⟨dst,mem,List.all_eq_true.mp checked _ mem⟩

theorem all_returns {n : Nat} (hn : 5 < n) {s : State n} {a : Move n}
    (r : Reach true s) (sep : ¬aligned s.pos) (l : legal true s a)
    (ret : aligned (step s a).pos) :
    ∃ dst, (project hn (view (step s a)),dst) ∈ sampled ∧
      row (project hn (view (step s a))) dst = true := by
  obtain ⟨x,y,z,i,j,k,eq⟩ := return_key hn r sep l ret
  rw [eq]
  exact landing_row x y z i j k

end EC5.Sample"""
write('Sample',source)
paths_src = """import Sample
namespace EC5.Sample
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

"""
for s in land:
    paths_src+=f'def {dist(s)} : List (Move 5) := ['+', '.join(paths[s])+']\n'
paths_src+='\ndef routes : List (View 5 × List (Move 5)) := [\n  '+',\n  '.join(f'({name(s)}, {dist(s)})' for s in land)+']\n'
paths_src+="""
theorem paths : routes.all (fun t => walk t.1 (view (opening 5)) t.2) = true := by
  decide +kernel

theorem covers_routes : ∀ x y z : Peg, x ≠ y → x ≠ z → y ≠ z →
    routes.any (fun t => same t.1 (arrival x y z)) = true := by decide +kernel

theorem reachable (x y z : Peg) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    Arrived (arrival x y z) := by
  obtain ⟨⟨v,ms⟩,mem,eq⟩ := List.any_eq_true.mp (covers_routes x y z a b c)
  change same v (arrival x y z) = true at eq
  rw [← (same_iff _ _).mp eq]
  exact walk_sound (moves:=ms) .initial (List.all_eq_true.mp paths _ mem)

theorem reentry_reachable {n : Nat} (hn : 5 < n) {s : State n} {a : Move n}
    (r : Reach true s) (sep : ¬aligned s.pos) (l : legal true s a)
    (ret : aligned (step s a).pos) :
    Arrived (project hn (view (step s a))) := by
  obtain ⟨x,y,z,i,j,k,eq⟩ := return_key hn r sep l ret
  rw [eq]
  exact reachable x y z i j k

end EC5.Sample"""
write('Routes',paths_src)
print(len(roots),'sample rows',len(keys),'views',sum(len(paths[s]) for s in land),'moves on arrival routes')
