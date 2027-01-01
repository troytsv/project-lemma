import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic

/- A bridge between indexed weighted families and common-face counts.
   Indices need not have distinct images. Weights may have either sign. -/

set_option autoImplicit false

namespace CoverFaces
open Finset

variable {α ι : Type*} [DecidableEq α]

def mass (I : Finset ι) (A : ι → Finset α) (w : ι → ℤ) (U : Finset α) : ℤ :=
  ∑ i ∈ I, if U ⊆ A i then w i else 0

private theorem column {S B J : Finset α} {j : ℕ}
    (hB : B ⊆ S) (hj : J.card ≤ j) (z : ℤ) :
    (∑ U ∈ (S.powersetCard j).filter (J ⊆ ·), if U ⊆ B then z else 0) =
      if J ⊆ B then ((B.card - J.card).choose (j - J.card) : ℤ) * z else 0 := by
  by_cases h : J ⊆ B
  · have cut : ((S.powersetCard j).filter (J ⊆ ·)).filter (· ⊆ B) =
        (B.powersetCard j).filter (J ⊆ ·) := by
      ext U
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun p => ⟨⟨p.2, p.1.1.2⟩, p.1.2⟩,
        fun p => ⟨⟨⟨Finset.Subset.trans p.1.1 hB, p.1.2⟩, p.2⟩, p.1.1⟩⟩
    rw [ite_eq_left h, ← sum_filter, cut, sum_const,
      card_filter_powersetCard_subset J B j h hj, nsmul_eq_mul]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro U hU
    exact ite_eq_right fun h' => h (Finset.Subset.trans (mem_filter.mp hU).2 h')

variable {S : Finset α} (I : Finset ι) (A : ι → Finset α) (w : ι → ℤ)

/-- Add the incidence sums through J at the intermediate level j. -/
theorem through (fit : ∀ i ∈ I, A i ⊆ S) {J : Finset α} {j : ℕ}
    (hj : J.card ≤ j) :
    (∑ U ∈ (S.powersetCard j).filter (J ⊆ ·), mass I A w U) =
      ∑ i ∈ I, if J ⊆ A i then
        (((A i).card - J.card).choose (j - J.card) : ℤ) * w i else 0 := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun i hi => column (fit i hi) hj (w i)

/-- Ordered pairs, including the diagonal. This is the same identity on intersections. -/
theorem square (fit : ∀ i ∈ I, A i ⊆ S) (j : ℕ) :
    (∑ U ∈ S.powersetCard j, mass I A w U * mass I A w U) =
      ∑ i ∈ I, ∑ b ∈ I, ((A i ∩ A b).card.choose j : ℤ) * (w i * w b) := by
  unfold mass
  simp only [sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have sub : A i ∩ A b ⊆ S := Finset.Subset.trans inter_subset_left (fit i hi)
  have one : (∑ U ∈ S.powersetCard j, if U ⊆ A i ∩ A b then w i * w b else 0) =
      ((A i ∩ A b).card.choose j : ℤ) * (w i * w b) := by
    simpa using column (J := ∅) sub (show (∅ : Finset α).card ≤ j from Nat.zero_le j)
      (w i * w b)
  refine Eq.trans ?_ one
  apply sum_congr rfl
  intro U _
  by_cases x : U ⊆ A i
  · by_cases y : U ⊆ A b
    · have z : U ⊆ A i ∩ A b := fun _ h => mem_inter.mpr ⟨x h, y h⟩
      rw [ite_eq_left x, ite_eq_left y, ite_eq_left z]
    · have z : ¬ U ⊆ A i ∩ A b := fun h => y (Finset.Subset.trans h inter_subset_right)
      rw [ite_eq_right y, mul_zero, ite_eq_right z]
  · have z : ¬ U ⊆ A i ∩ A b := fun h => x (Finset.Subset.trans h inter_subset_left)
    rw [ite_eq_right x, zero_mul, ite_eq_right z]

end CoverFaces
