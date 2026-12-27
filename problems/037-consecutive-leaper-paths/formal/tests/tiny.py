"""The six junction rectangles. Generate literal arrays with a physical inverse."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from physical import colour, ports, graph, tour, maximal
import fold, narrow

def boards():
    for r,n in ((3,13),(4,16),(4,17),(5,19),(5,20),(5,21)):
        if n==4*r+1:
            L,R=(tour(graph(fold.pieces(r,a))) for a in (0,1))
            C=fold.walk(r,True)
        else:
            L,R=(tour(graph(narrow.layout(r,n,a))) for a in (0,1))
            C=narrow.build(r,n,True)
        yield r,n,L,R,C

def array(values,width):
    return ',\n     '.join(','.join(str(v).replace(' ','') for v in values[i:i+width])
                             for i in range(0,len(values),width))

def loop(r,n,name,walk,a=None):
    m=len(walk)
    if a is None: maximal(r,n,walk,True)
    else: colour(r,n,walk,a)
    inverse={z:i for i,z in enumerate(walk)}
    inv=[inverse.get((i,j),0) for i in range(3*r+1) for j in range(n)]
    print(f"""
def {name} (i : Fin {m}) : Cell {3*r+1} {n} :=
  let v : Array (Cell {3*r+1} {n}) :=
    #[{array(walk,10)}]
  v[i.val]'i.isLt

def {name}Index (z : Cell {3*r+1} {n}) : Fin {m} :=
  let v : Array (Fin {m}) :=
    #[{array(inv,n)}]
  v[{n}*z.1.val+z.2.val]'(show {n}*z.1.val+z.2.val<{(3*r+1)*n} by omega)
""")
    def contact(s):
        x,y=min(ports(r,walk,True,s).values())
        return str(x)+','+str(y)+',by unfold Boundary Band family; decide +kernel,⟨'+str(inverse[x])+','+str(inverse[y])+',by decide +kernel⟩'
    if a is not None:
        print(f"""theorem {name}_input : ColourLoop {r} {n} {a} {name} := by
  apply read_colour (r:={r}) (a:={a}) {name} {name}Index
  · decide
  · decide +kernel
  · unfold Leap Gap
    decide +kernel
  · decide +kernel
  · unfold Middle
    decide +kernel
  exact ⟨{contact(a)}⟩""")
    else:
        x,y=min(ports(r,walk,True,0).values())
        u,v=min(ports(r,walk,True,1).values())
        print(f"""theorem cycle_input : ClosedSeed {r} {n} := by
  obtain ⟨p,c⟩ := read_cycle (r:={r}) {name} {name}Index (by decide)
    (by decide +kernel) (by unfold Leap Gap; decide +kernel)
  refine ⟨{m},{name},rfl,p,c,{x},{y},{u},{v},?_,?_,?_,?_⟩
  · unfold Boundary Band family
    decide +kernel
  · exact ⟨{inverse[x]},{inverse[y]},by decide +kernel⟩
  · unfold Boundary Band family
    decide +kernel
  exact ⟨{inverse[u]},{inverse[v]},by decide +kernel⟩""")

def proof(r,n,L,R,C):
    print(f"""module

public import Witness

@[expose] public section

namespace Thin.Junction{n}
open Zebra

-- The two alternating families and the closed tour on {3*r+1} rows, {n} columns.
set_option maxRecDepth 4096""")
    loop(r,n,'first',L,0)
    loop(r,n,'second',R,1)
    loop(r,n,'closed',C)
    print(f"""
theorem seeds : TwoLists {r} {n} ∧ ClosedSeed {r} {n} := by
  refine ⟨?_,cycle_input⟩
  intro a ha
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · exact ⟨{len(L)},first,first_input⟩
  exact ⟨{len(R)},second,second_input⟩

end Thin.Junction{n}""")

if __name__=='__main__':
    import io,contextlib,hashlib
    for r,n,L,R,C in boards():
        f=Path(__file__).resolve().parent.parent/'formal'/f'Junction{n}.lean'
        with contextlib.redirect_stdout(io.StringIO()) as s:
            proof(r,n,L,R,C)
        raw=s.getvalue().encode('utf8')
        assert f.read_bytes()==raw
        print(r,n,len(L),len(R),len(C),hashlib.sha256(raw).hexdigest())
