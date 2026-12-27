import FourTrap

/-! Dropping repeated endpoints from both progression tests defeats the
five-shift estimate even if every triple of distinct terms is tested. -/
namespace AbelianFour.Stability.FiveProbe
open AbelianTriple AbelianFour.Literal

def noDistinctLine (U : Finset Mixed) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x+z = y+y → x=z

def twoLevels : Finset Mixed :=
  {(2,0),(4,0),(0,1),(0,2),(5,0),(1,0),(3,1),(3,2)}

def fivePoints : Finset Mixed := {(0,0),(2,0),(0,1),(2,1),(3,0)}

theorem repeated :
    noDistinctLine twoLevels ∧ noDistinctLine fivePoints ∧
    ¬ Free twoLevels ∧ ¬ Free fivePoints ∧ twoLevels.card = 8 ∧
    fivePoints.card = 5 ∧ (sums twoLevels fivePoints).card = 16 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold noDistinctLine
    decide +kernel
  · unfold noDistinctLine
    decide +kernel
  · intro h
    have bad := h (0,1) (by decide +kernel) (3,1) (by decide +kernel)
      (0,1) (by decide +kernel) (by decide +kernel)
    exact (show ((0,1) : Mixed) ≠ (3,1) by decide +kernel) bad.1
  · intro h
    have bad := h (0,0) (by decide +kernel) (3,0) (by decide +kernel)
      (0,0) (by decide +kernel) (by decide +kernel)
    exact (show ((0,0) : Mixed) ≠ (3,0) by decide +kernel) bad.1
  all_goals decide +kernel

end AbelianFour.Stability.FiveProbe
