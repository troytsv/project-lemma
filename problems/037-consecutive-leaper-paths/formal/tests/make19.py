"""Emit just one independent odd-width control from the existing witnesses."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from physical import attach, colour, ports, graph, tour, maximal

def array(values,width):
    return ',\n     '.join(','.join(str(v).replace(' ','') for v in values[i:i+width])
                             for i in range(0,len(values),width))

def loop(name,walk,a=None):
    m=len(walk)
    if a is None: maximal(4,19,walk,True)
    else: colour(4,19,walk,a)
    inverse={z:i for i,z in enumerate(walk)}
    inv=[inverse.get((i,j),0) for i in range(13) for j in range(19)]
    print(f"""
def {name} (i : Fin {m}) : Cell 13 19 :=
  let v : Array (Cell 13 19) :=
    #[{array(walk,10)}]
  v[i.val]'i.isLt

def {name}Index (z : Cell 13 19) : Fin {m} :=
  let v : Array (Fin {m}) :=
    #[{array(inv,19)}]
  v[19*z.1.val+z.2.val]'(show 19*z.1.val+z.2.val<247 by omega)
""")
    def contact(s):
        x,y=ports(4,walk,True,s)[s]
        return str(x)+','+str(y)+',by unfold Boundary Band family; decide +kernel,⟨'+str(inverse[x])+','+str(inverse[y])+',by decide +kernel⟩'
    if a is not None:
        print(f"""theorem {name}_input : ColourLoop 4 19 {a} {name} := by
  apply read_colour (r:=4) (a:={a}) {name} {name}Index
  · decide
  · decide +kernel
  · unfold Leap Gap
    decide +kernel
  · decide +kernel
  · unfold Middle
    decide +kernel
  exact ⟨{contact(a)}⟩""")
    else:
        x,y=ports(4,walk,True,0)[0]
        u,v=ports(4,walk,True,1)[1]
        print(f"""theorem cycle_input : ClosedSeed 4 19 := by
  obtain ⟨p,c⟩ := read_cycle (r:=4) {name} {name}Index (by decide)
    (by decide +kernel) (by unfold Leap Gap; decide +kernel)
  refine ⟨{m},{name},rfl,p,c,{x},{y},{u},{v},?_,?_,?_,?_⟩
  · unfold Boundary Band family
    decide +kernel
  · exact ⟨{inverse[x]},{inverse[y]},by decide +kernel⟩
  · unfold Boundary Band family
    decide +kernel
  exact ⟨{inverse[u]},{inverse[v]},by decide +kernel⟩""")

print("""module

public import Witness

@[expose] public section

namespace Nineteen
open Thin Zebra

-- Ordered lists and inverse indices on the 13 by 19 board.
-- The two family cycles have lengths 96 and 94, not a common 95.
set_option maxRecDepth 4096""")
A,where,cuts=attach.core(4,19)
assert where==[0,1]
loop('first',tour(graph(A[0])),0)
loop('second',tour(graph(A[1])),1)
loop('closed',attach.attach(4,19,True))
print("""
theorem seeds : TwoLists 4 19 ∧ ClosedSeed 4 19 := by
  refine ⟨?_,cycle_input⟩
  intro a ha
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · exact ⟨96,first,first_input⟩
  exact ⟨94,second,second_input⟩

theorem odd_width (q : ℕ) : Sharp 4 (19+18*q) :=
  from_seed (by decide) (by decide) seeds.1 seeds.2 q rfl

end Nineteen""")
