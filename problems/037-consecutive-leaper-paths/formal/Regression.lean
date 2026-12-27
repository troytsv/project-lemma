module

public import Nineteen

@[expose] public section

namespace OddTest
open Zebra Thin Nineteen

/-- The program which supplied the input walks chose the opposite
    orientation here. Test both ordered questions directly on the board. -/
theorem opposite :
    (∃ f : Fin 190 → Cell 13 19, IsPath (Leap 4) f ∧ f 93=(4,9) ∧ f 94=(8,4)) ∧
    (∃ g : Fin 190 → Cell 13 19, IsPath (Leap 4) g ∧ g 95=(8,4) ∧ g 96=(4,9)) := by
  let x : Cell 13 19 := (4,9)
  let y : Cell 13 19 := (8,4)
  have a : Middle (r:=4) x := by unfold Middle x; decide
  have b : Middle (r:=4) y := by unfold Middle y; decide
  have h : Force 4 19 := (odd_width 0).2.2
  constructor
  · obtain ⟨f,p,i,j,t,s,u,v⟩ := h x y a b (by unfold Leap Gap x y; decide)
    rw [show portion 4 19 (tone (r:=4) x)=94 by unfold x; decide +kernel] at t
    rw [show i=(93:Fin 190) from Fin.ext (by change i.val=93; omega)] at u
    rw [show j=(94:Fin 190) from Fin.ext (by change j.val=94; omega)] at v
    exact ⟨f,p,u,v⟩
  obtain ⟨f,p,i,j,t,s,u,v⟩ := h y x b a (by unfold Leap Gap x y; decide)
  rw [show portion 4 19 (tone (r:=4) y)=96 by unfold y; decide +kernel] at t
  rw [show i=(95:Fin 190) from Fin.ext (by change i.val=95; omega)] at u
  rw [show j=(96:Fin 190) from Fin.ext (by change j.val=96; omega)] at v
  exact ⟨f,p,u,v⟩

/-- Change the very first entry of the 96-cycle to its successor.
    It still has 96 indices and all coordinates are on the board. -/
def changed (i : Fin 96) := if i=0 then first 1 else first i

theorem failed_input :
    firstIndex (first 0)=0 ∧ firstIndex (changed 0)≠0 ∧
    IsPath (Leap 4) first ∧ ¬ IsPath (Leap 4) changed := by
  refine ⟨by decide +kernel,by decide +kernel,first_input.1,?_⟩
  intro h
  exact (by decide : (0:Fin 96)≠1) (h.1 (show changed 0=changed 1 by decide +kernel))

end OddTest
