module

public import Proof.Witness

@[expose] public section

namespace Thin.Junction13
open Zebra

-- The two alternating families and the closed tour on 10 rows, 13 columns.
set_option maxRecDepth 4096

def first (i : Fin 52) : Cell 10 13 :=
  let v : Array (Cell 10 13) :=
    #[(0,0),(3,4),(0,8),(3,12),(7,9),(4,5),(1,1),(5,4),(2,0),(6,3),
     (2,6),(6,9),(2,12),(5,8),(1,11),(4,7),(0,10),(3,6),(7,3),(3,0),
     (0,4),(3,8),(0,12),(4,9),(1,5),(5,2),(9,5),(6,1),(2,4),(6,7),
     (2,10),(5,6),(9,3),(5,0),(8,4),(4,1),(7,5),(3,2),(0,6),(3,10),
     (7,7),(4,11),(8,8),(5,12),(9,9),(6,5),(2,8),(6,11),(9,7),(5,10),
     (8,6),(4,3)]
  v[i.val]'i.isLt

def firstIndex (z : Cell 10 13) : Fin 52 :=
  let v : Array (Fin 52) :=
    #[0,0,0,0,20,0,38,0,2,0,16,0,22,
     0,6,0,0,0,24,0,0,0,0,0,14,0,
     8,0,0,0,28,0,10,0,46,0,30,0,12,
     19,0,37,0,1,0,17,0,21,0,39,0,3,
     0,35,0,51,0,5,0,15,0,23,0,41,0,
     33,0,25,0,7,0,31,0,13,0,49,0,43,
     0,27,0,9,0,45,0,29,0,11,0,47,0,
     0,0,0,18,0,36,0,40,0,4,0,0,0,
     0,0,0,0,34,0,50,0,42,0,0,0,0,
     0,0,0,32,0,26,0,48,0,44,0,0,0]
  v[13*z.1.val+z.2.val]'(show 13*z.1.val+z.2.val<130 by omega)

theorem first_input : ColourLoop 3 13 0 first := by
  apply read_colour (r:=3) (a:=0) first firstIndex
  · decide
  · decide +kernel
  · unfold Leap Gap
    decide +kernel
  · decide +kernel
  · unfold Middle
    decide +kernel
  exact ⟨(3, 0),(7, 3),by unfold Boundary Band family; decide +kernel,⟨19,18,by decide +kernel⟩⟩

def second (i : Fin 52) : Cell 10 13 :=
  let v : Array (Cell 10 13) :=
    #[(0,3),(4,0),(1,4),(5,1),(2,5),(6,2),(9,6),(6,10),(2,7),(5,11),
     (1,8),(4,12),(0,9),(3,5),(7,8),(3,11),(0,7),(4,10),(1,6),(5,3),
     (9,0),(6,4),(9,8),(6,12),(2,9),(5,5),(8,1),(4,4),(7,0),(3,3),
     (7,6),(3,9),(7,12),(4,8),(8,11),(5,7),(9,10),(6,6),(2,3),(6,0),
     (9,4),(6,8),(9,12),(5,9),(8,5),(4,2),(0,5),(3,1),(7,4),(3,7),
     (7,10),(4,6)]
  v[i.val]'i.isLt

def secondIndex (z : Cell 10 13) : Fin 52 :=
  let v : Array (Fin 52) :=
    #[0,0,0,0,0,46,0,16,0,12,0,0,0,
     0,0,0,0,2,0,18,0,10,0,0,0,0,
     0,0,0,38,0,4,0,8,0,24,0,0,0,
     0,47,0,29,0,13,0,49,0,31,0,15,0,
     1,0,45,0,27,0,51,0,33,0,17,0,11,
     0,3,0,19,0,25,0,35,0,43,0,9,0,
     39,0,5,0,21,0,37,0,41,0,7,0,23,
     28,0,0,0,48,0,30,0,14,0,50,0,32,
     0,26,0,0,0,44,0,0,0,0,0,34,0,
     20,0,0,0,40,0,6,0,22,0,36,0,42]
  v[13*z.1.val+z.2.val]'(show 13*z.1.val+z.2.val<130 by omega)

theorem second_input : ColourLoop 3 13 1 second := by
  apply read_colour (r:=3) (a:=1) second secondIndex
  · decide
  · decide +kernel
  · unfold Leap Gap
    decide +kernel
  · decide +kernel
  · unfold Middle
    decide +kernel
  exact ⟨(4, 0),(0, 3),by unfold Boundary Band family; decide +kernel,⟨1,0,by decide +kernel⟩⟩

def closed (i : Fin 102) : Cell 10 13 :=
  let v : Array (Cell 10 13) :=
    #[(0,0),(3,4),(0,8),(3,12),(7,9),(4,5),(1,1),(5,4),(2,0),(6,3),
     (2,6),(6,9),(2,12),(5,8),(1,11),(4,7),(0,10),(3,6),(7,3),(3,0),
     (6,4),(9,0),(5,3),(1,6),(4,10),(0,7),(3,11),(7,8),(3,5),(0,9),
     (4,12),(1,8),(5,11),(2,7),(6,10),(9,6),(6,2),(2,5),(5,1),(1,4),
     (4,0),(0,3),(4,6),(7,10),(3,7),(7,4),(3,1),(0,5),(4,2),(8,5),
     (5,9),(9,12),(6,8),(9,4),(6,0),(2,3),(6,6),(9,10),(5,7),(8,11),
     (4,8),(7,12),(3,9),(7,6),(3,3),(7,0),(4,4),(8,1),(5,5),(2,9),
     (6,12),(3,8),(0,12),(4,9),(1,5),(5,2),(9,5),(6,1),(2,4),(6,7),
     (2,10),(5,6),(9,3),(5,0),(8,4),(4,1),(7,5),(3,2),(0,6),(3,10),
     (7,7),(4,11),(8,8),(5,12),(9,9),(6,5),(2,8),(6,11),(9,7),(5,10),
     (8,6),(4,3)]
  v[i.val]'i.isLt

def closedIndex (z : Cell 10 13) : Fin 102 :=
  let v : Array (Fin 102) :=
    #[0,0,0,41,0,47,88,25,2,29,16,0,72,
     0,6,0,0,39,74,23,0,31,0,0,14,0,
     8,0,0,55,78,37,10,33,96,69,80,0,12,
     19,46,87,64,1,28,17,44,71,62,89,26,3,
     40,85,48,101,66,5,42,15,60,73,24,91,30,
     83,38,75,22,7,68,81,58,13,50,99,32,93,
     54,77,36,9,20,95,56,79,52,11,34,97,70,
     65,0,0,18,45,86,63,90,27,4,43,0,61,
     0,67,0,0,84,49,100,0,92,0,0,59,0,
     21,0,0,82,53,76,35,98,0,94,57,0,51]
  v[13*z.1.val+z.2.val]'(show 13*z.1.val+z.2.val<130 by omega)

theorem cycle_input : ClosedSeed 3 13 := by
  obtain ⟨p,c⟩ := read_cycle (r:=3) closed closedIndex (by decide)
    (by decide +kernel) (by unfold Leap Gap; decide +kernel)
  refine ⟨102,closed,rfl,p,c,(3, 0),(7, 3),(4, 0),(0, 3),?_,?_,?_,?_⟩
  · unfold Boundary Band family
    decide +kernel
  · exact ⟨19,18,by decide +kernel⟩
  · unfold Boundary Band family
    decide +kernel
  exact ⟨40,41,by decide +kernel⟩

theorem seeds : TwoLists 3 13 ∧ ClosedSeed 3 13 := by
  refine ⟨?_,cycle_input⟩
  intro a ha
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · exact ⟨52,first,first_input⟩
  exact ⟨52,second,second_input⟩

end Thin.Junction13
