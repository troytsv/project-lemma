import FourLiteral

/-! Each freeness assumption in the five-shift gap is necessary. -/

namespace AbelianFour.Stability.FiveProbe

open AbelianFour.Literal
open AbelianTriple

/-- The complement of the negatives of the four rows. -/
def crossShifts : Finset Point := {(0,1),(1,0),(1,1),(1,2),(2,1)}

/-- The row square is free. The shifts contain the line with first coordinate one. -/
theorem without_shift_free :
    Free rows ∧ ¬ Free crossShifts ∧ rows.card = 4 ∧ crossShifts.card = 5 ∧
      (sums rows crossShifts).card = 8 ∧
      ¬ rows.card ≤ 7 * ((sums rows crossShifts).card - 2 * rows.card) := by
  have hn : rows.card = 4 := eight_sums.2.2.1
  have hb : (sums rows crossShifts).card = 8 := by decide +kernel
  refine ⟨eight_sums.1, ?_, hn, by decide +kernel, hb, ?_⟩
  · intro h
    have e := h (1,0) (by decide +kernel) (1,1) (by decide +kernel)
      (1,2) (by decide +kernel) (by decide +kernel)
    exact (show ((1,0) : Point) ≠ (1,1) by decide +kernel) e.1
  · rw [hb, hn]
    decide +kernel

abbrev Space := ZMod 3 × ZMod 3 × ZMod 3

def planeRows : Finset Space :=
  {(0,0,0),(0,1,0),(0,2,0),(1,0,0),(1,1,0),(1,2,0),(2,0,0),(2,1,0),(2,2,0)}

def binaryShifts : Finset Space := {(0,0,0),(0,1,0),(1,0,0),(1,1,0),(0,0,1)}

/-- Five free shifts occupy two levels. The full row plane gives exactly two planes of sums. -/
theorem without_row_free :
    ¬ Free planeRows ∧ Free binaryShifts ∧ planeRows.card = 9 ∧ binaryShifts.card = 5 ∧
      (sums planeRows binaryShifts).card = 18 ∧
      ¬ planeRows.card ≤ 7 * ((sums planeRows binaryShifts).card - 2 * planeRows.card) := by
  have hn : planeRows.card = 9 := by decide +kernel
  have hb : (sums planeRows binaryShifts).card = 18 := by decide +kernel
  refine ⟨?_, ?_, hn, by decide +kernel, hb, ?_⟩
  · intro h
    have e := h (0,0,0) (by decide +kernel) (0,1,0) (by decide +kernel)
      (0,2,0) (by decide +kernel) (by decide +kernel)
    exact (show ((0,0,0) : Space) ≠ (0,1,0) by decide +kernel) e.1
  · unfold Free
    decide +kernel
  · rw [hb, hn]
    decide +kernel

end AbelianFour.Stability.FiveProbe
