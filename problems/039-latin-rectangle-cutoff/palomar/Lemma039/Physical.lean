module

public import Lemma039.Centers

@[expose] public section

open Finset
namespace LatinGrid

/-- A displayed 3 by 14 array before repair. The neighboring input
    changes only the third row. -/
def opening (alt : Bool) (i : Fin 3) (j : Fin 14) : Fin 14 :=
  if i = 0 then j else if i = 1 then
    if j = 0 then 0 else if j = 13 then 1 else j+1
  else if alt then j+3 else if j = 12 then 1 else if j = 13 then 0 else j+2

def traded (alt : Bool) (r i : Fin 3) (j : Fin 14) :=
  opening alt i (if i = r then Equiv.swap 0 1 j else j)

theorem original_rows :
    ∀ a i p q, opening a i p = opening a i q → p = q := by decide

theorem new_clash :
    opening false 0 0 = opening false 1 0 ∧
    (∀ j, traded false 1 0 j ≠ traded false 1 1 j) ∧
    traded false 1 1 0 = traded false 1 2 0 := by decide

theorem all_rows_clear :
    (∀ j i l, traded false 0 i j = traded false 0 l j → i = l) ∧
    (∀ j i l, traded true 1 i j = traded true 1 l j → i = l) := by decide

/-- Two independent moves of one physical position. -/
def coincident (p : Fin 14) :=
  #{ab : Leap 3 × Leap 3 | step ab.1 p = step ab.2 p}

theorem edge_clash :
    coincident 0 = 12 ∧ coincident 3 = 6 ∧
    (∑ a : Leap 3, (step a (3 : Fin 14)).val) = 18 ∧
    (∑ a : Leap 3, (step a (0 : Fin 14)).val) = 6 := by decide

end LatinGrid
