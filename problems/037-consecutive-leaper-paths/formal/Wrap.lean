module

public import Witness

@[expose] public section

namespace Wrap
open Thin Zebra
set_option maxRecDepth 4096

/-- The two peeled chains on the 10 by 15 board, in closing order. -/
def good (i : Fin 118) : Cell 10 15 :=
  let v : Array (Cell 10 15) :=
    #[(3,2),(7,5),(4,1),(1,5),(4,9),(8,6),(4,3),(1,7),(4,11),(8,8),
     (4,5),(1,9),(4,13),(8,10),(5,14),(2,10),(6,13),(9,9),(5,12),(2,8),
     (5,4),(9,1),(6,5),(2,2),(5,6),(1,3),(5,0),(9,3),(6,7),(2,4),
     (6,1),(9,5),(5,2),(2,6),(6,3),(9,7),(6,11),(2,14),(5,10),(9,13),
     (6,9),(2,12),(5,8),(1,11),(4,7),(7,3),(3,0),(0,4),(3,8),(7,11),
     (3,14),(0,10),(3,6),(7,9),(3,12),(0,8),(3,4),(7,7),(3,10),(6,14),
     (2,11),(6,8),(9,4),(6,0),(2,3),(5,7),(8,11),(4,8),(7,12),(3,9),
     (0,13),(4,10),(7,14),(3,11),(0,7),(3,3),(7,6),(4,2),(0,5),(3,1),
     (7,4),(3,7),(0,3),(4,0),(8,3),(4,6),(7,2),(3,5),(0,1),(4,4),
     (7,8),(4,12),(0,9),(3,13),(7,10),(4,14),(1,10),(5,13),(8,9),(5,5),
     (1,8),(5,11),(8,7),(5,3),(1,6),(5,9),(8,5),(5,1),(2,5),(6,2),
     (9,6),(6,10),(2,7),(6,4),(9,8),(6,12),(2,9),(6,6)]
  v[i.val]'i.isLt

/-- Reverse the second chain alone. -/
def other (i : Fin 118) := good (if _h : i.val<59 then i else ⟨176-i.val,by omega⟩)

def idx (z : Cell 10 15) : Fin 118 :=
  let v : Array (Fin 118) :=
    #[0,88,0,82,47,78,0,74,55,92,51,0,0,70,0,
     0,0,0,25,0,3,104,7,100,11,96,43,0,0,0,
     0,0,23,64,29,108,33,112,19,116,15,60,41,0,37,
     46,79,0,75,56,87,52,81,48,69,58,73,54,93,50,
     83,2,77,6,89,10,85,44,67,4,71,8,91,12,95,
     26,107,32,103,20,99,24,65,42,105,38,101,18,97,14,
     63,30,109,34,113,22,117,28,61,40,111,36,115,16,59,
     0,0,86,45,80,1,76,57,90,53,94,49,68,0,72,
     0,0,0,84,0,106,5,102,9,98,13,66,0,0,0,
     0,21,0,27,62,31,110,35,114,17,0,0,0,39,0]
  v[15*z.1.val+z.2.val]'(show 15*z.1.val+z.2.val<150 by omega)

theorem close_test :
    (IsPath (Leap 3) good ∧ Closes (Leap 3) good) ∧
    (IsPath (Leap 3) other ∧ ¬ Closes (Leap 3) other) ∧
    other 0=(3,2) ∧ other 117=(6,14) ∧
    Link false other (5,0) (1,3) ∧ Link false other (4,0) (8,3) := by
  have right := read_cycle (r:=3) good idx (by decide)
    (by decide +kernel) (by unfold Leap Gap; decide +kernel)
  have orig : Function.Injective good := right.1.1
  have inj : Function.Injective other := by
    intro i j e
    unfold other at e
    have u := congrArg Fin.val (orig e)
    apply Fin.ext
    split at u <;> split at u
    · exact u
    · change i.val=176-j.val at u; omega
    · change 176-i.val=j.val at u; omega
    change 176-i.val=176-j.val at u; omega
  have h : ∀ i : Fin 118, i.val+1 < 118 → Leap 3 (other i) (other (turn i)) := by
    unfold Leap Gap
    decide +kernel
  refine ⟨right,⟨⟨inj,?_⟩,?_⟩,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i j p
    have z : turn i=j := Fin.ext ((turn_val i (by omega)).trans p.symm)
    exact z ▸ h i (by omega)
  · intro bad
    have q := bad.2 (117:Fin 118) 0 rfl rfl
    exact (by unfold Leap Gap; decide +kernel : ¬ Leap 3 (other 117) (other 0)) q
  · exact ⟨26,25,by decide +kernel⟩
  · exact ⟨93,92,by decide +kernel⟩

end Wrap
