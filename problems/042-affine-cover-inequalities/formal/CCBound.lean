import CCConnected
import LeanPlayground.CoverFree.Stehlik

namespace CriticalJoin
open Finset
set_option autoImplicit false

variable {α : Type*} {H : Finset (Finset α)} {V : Finset α}

/-- The candidates agree, including the uncovered convention for the infimum. -/
theorem sameNumber [DecidableEq α] (H : Finset (Finset α)) (V : Finset α) :
    CoverFree.coverNum H V = H.coveringNum V := by
  unfold CoverFree.coverNum Finset.coveringNum
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨C,sub,size,all⟩
    exact ⟨C,⟨sub,fun x hx => CoverFree.mem_sup_id.mp (all hx)⟩,size⟩
  · rintro ⟨C,⟨sub,cov⟩,size⟩
    exact ⟨C,sub,size,fun x hx => CoverFree.mem_sup_id.mpr (cov x hx)⟩

/-- Restriction after deleting a label costs exactly as much as covering
the remaining labels by the original sets. This uses downward closure. -/
theorem sameErasure [DecidableEq α] (critical : H.IsCriticalCover V) (x : α) :
    (H.inducedFamily (V.erase x)).coveringNum (V.erase x) =
      CoverFree.coverNum H (V.erase x) := by
  rw [sameNumber]
  apply coveringNum_inducedFamily_eq_of_isLowerSet critical.1
  exact fun y hy => critical.2.2.1 y (mem_erase.mp hy).2

theorem criticalOrder (critical : H.IsCriticalCover V) (connected : (H.pairGraphOn V).Connected) :
    2*H.coveringNum V ≤ V.card+1 := by
  classical
  have drop : ∀ x ∈ V, CoverFree.coverNum H (V.erase x)+1 = CoverFree.coverNum H V := by
    intro x hx
    rw [← sameErasure critical x,sameNumber]
    exact ((isCriticalCover_iff H V).mp critical).2.2.2 x hx
  rw [← sameNumber]
  exact CoverFree.stehlikBound H V critical.2.2.1 drop (cut connected)

end CriticalJoin
