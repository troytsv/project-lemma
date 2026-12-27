module

public import CompareAll

@[expose] public section
namespace Adverse
open Absolute

/-- For D=2 the 150-visit bound is sharp and the jump is legal, but
    it cannot be used on any such path, regardless of its visit index. -/
theorem too_early :
    PathMaximum 4 15 ∧ Adjacent (r:=4) (n:=15) (4,0) (8,5) ∧
    ∀ k, ¬ Occurs (r:=4) (n:=15) (4,0) (8,5) k := by
  have s := Compare.all 4 15 (by decide) (by decide)
  refine ⟨⟨s.1,s.2.1⟩,by unfold Adjacent distance;decide,?_⟩
  rintro k ⟨f,h,i,j,a,b,x,y⟩
  have nx : Thin.turn i=j := Fin.ext ((Thin.turn_val _ (by omega)).trans (by omega))
  have mid : Thin.Middle (r:=4) (f i) ∧ Thin.Middle (r:=4) (f (Thin.turn i)) := by
    rw [nx,x,y]; unfold Thin.Middle;decide
  obtain ⟨u,q,odd,e⟩ := Thin.outer_required (r:=4) (n:=15) (by decide) rfl rfl
    (Compare.path.mp h) rfl _ mid
  rw [nx] at q
  rcases q with rfl|rfl
  · rw [x] at odd
    exact (by decide : (0:ℕ)%2≠1) odd
  rw [y] at e
  exact (by decide : ¬ ((5:ℕ)≤4 ∨ 2*4+2≤5)) e

theorem next_two :
    Occurs (r:=4) (n:=16) (4,0) (8,5) 80 ∧
    Occurs (r:=4) (n:=17) (4,0) (8,5) 86 ∧
    Occurs (r:=4) (n:=17) (8,5) (4,0) 84 ∧
    ¬Occurs (r:=4) (n:=17) (4,0) (8,5) 84 := by
  have a := Compare.position_exact (r:=4) (n:=16) (by decide) (by decide)
  have b := Compare.position_exact (r:=4) (n:=17) (by decide) (by decide)
  unfold MiddlePositions at a b
  rw [a _ _ _ (by unfold Middle;decide) (by unfold Middle;decide),
      b (4,0) (8,5) 86 (by unfold Middle;decide) (by unfold Middle;decide),
      b (8,5) (4,0) 84 (by unfold Middle;decide) (by unfold Middle;decide),
      b (4,0) (8,5) 84 (by unfold Middle;decide) (by unfold Middle;decide)]
  unfold Position distance;decide +kernel

open Thin.Junction13

def changed (i : Fin 52) : Cell 3 13 := if i=4 then (0,8) else first i

theorem same_edges :
    Cycle (r:=3) first ∧
    (∀ i, Adjacent (changed i) (changed (Thin.turn i))) ∧
    firstIndex (changed 4)=2 ∧ changed 2=changed 4 ∧ ¬Path changed := by
  refine ⟨Compare.cycle.mpr ⟨first_input.1,first_input.2.1⟩,?_,by decide +kernel,
    by decide +kernel,?_⟩
  · unfold Adjacent distance; decide +kernel
  exact fun h => (by decide : (2:Fin 52)≠4) (h.1 (show changed 2=changed 4 by decide +kernel))

def via (x y p : Cell 3 13) := Adjacent x p ∧ Adjacent p y

/-- Simultaneous legal witnesses for the 01 and 45 switches.
    Both halves of the hypothetical switch 23 require the same auxiliary. -/
theorem auxiliary :
    (via (4,7) (5,8) (1,11) ∧ via (4,1) (5,0) (8,4) ∧
     via (4,11) (5,12) (8,8) ∧ via (4,5) (5,4) (1,1)) ∧
    (via (5,7) (4,8) (8,11) ∧ via (5,1) (4,0) (1,4) ∧
     via (5,11) (4,12) (1,8) ∧ via (5,5) (4,4) (8,1)) ∧
    ∀ p : Cell 3 13,
      (via (4,9) (5,10) p ↔ p=(8,6)) ∧ (via (4,3) (5,2) p ↔ p=(8,6)) ∧
      (via (5,9) (4,10) p ↔ p=(1,6)) ∧ (via (5,3) (4,2) p ↔ p=(1,6)) := by
  unfold via Adjacent distance
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [Cell,Prod.forall]
  decide +kernel

def little (last : Cell 3 10) (i : Fin 4) : Cell 3 10 :=
  if i.val=0 then (3,4) else if i.val=1 then (0,0) else if i.val=2 then (4,3) else last

/-- A length-four cycle can put two corners between the same central pair.
    Change the final corner to retain the last internal step and lose closure. -/
theorem four :
    Cycle (little (7,7)) ∧ Path (little (1,7)) ∧ ¬ Cycle (little (1,7)) := by
  have a : ∀ i j, little (7,7) i=little (7,7) j → i=j := by decide +kernel
  have b : ∀ i j, little (1,7) i=little (1,7) j → i=j := by decide +kernel
  refine ⟨⟨by decide,⟨fun {i j} => a i j,?_⟩,?_⟩,⟨fun {i j} => b i j,?_⟩,?_⟩
  · unfold Adjacent distance;decide +kernel
  · unfold Adjacent distance;decide +kernel
  · unfold Adjacent distance;decide +kernel
  intro bad
  exact (by unfold Adjacent distance;decide +kernel :
    ¬Adjacent (little (1,7) 3) (little (1,7) 0)) (bad.2.2 3 0 rfl rfl)

end Adverse
