import GCDefs

namespace CriticalJoin.Greedy
open Finset RealPrice
set_option autoImplicit false
universe u v

variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I J : Finset ι} {F : ι → Finset α} {W : Finset α} {y : ι → ℝ}

/-- Extend the exact cover on its positive IDs by zero. Each retained ID
meets W, so one of the point equations bounds its weight by one. -/
theorem sparse_view (sub : J ⊆ I) (pos : ∀ i ∈ J, 0 < y i)
    (hz : ∀ i, i ∉ J → y i = 0) (live : ∀ i ∈ J, 0 < orig F W i)
    (hx : ExactLoad J F W y) :
    ExactLoad I F W y ∧ mass I y = mass J y ∧ (∀ i, 0 ≤ y i) ∧
    (∀ i ∈ J, y i ≤ 1) ∧ I.filter (fun i => 0 < y i) = J := by
  classical
  have nn (i : ι) : 0 ≤ y i := by
    by_cases hi : i ∈ J
    · exact (pos i hi).le
    · exact (hz i hi).ge
  refine ⟨?_, ?_, nn, ?_, ?_⟩
  · intro a ha
    rw [← hx a ha]
    symm
    apply Finset.sum_subset sub
    intro i _ hi
    simp [hz i hi]
  · unfold mass
    symm
    exact Finset.sum_subset sub (fun i _ hi => hz i hi)
  · intro i hi
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (F i ∩ W).card from live i hi)
    obtain ⟨hai, haW⟩ := mem_inter.mp ha
    calc
      y i = (if a ∈ F i then y i else 0) := (ite_eq_left hai).symm
      _ ≤ ∑ j ∈ J, if a ∈ F j then y j else 0 := by
        refine single_le_sum (f := fun j => if a ∈ F j then y j else 0) ?_ hi
        intro j _
        split
        · exact nn j
        · exact le_rfl
      _ = 1 := hx a haW
  · refine Finset.ext fun i => ⟨fun h => ?_, fun hi => mem_filter.mpr ⟨sub hi, pos i hi⟩⟩
    by_contra hi
    exact (mem_filter.mp h).2.ne' (hz i hi)

end CriticalJoin.Greedy
