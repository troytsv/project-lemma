module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace Sparse16
open Finset
set_option autoImplicit false

/-- A homogeneous system with fewer rows than columns has a solution
nonzero on the indicated columns. No rank condition on the rows is needed. -/
theorem dependence {K : Type} [Field K] {α : Type} [DecidableEq α] {ι : Type} [DecidableEq ι]
    (F : Finset α) (I : Finset ι) (a : ι → α → K) (h : I.card < F.card) :
    ∃ d : α → K, (∃ x ∈ F, d x ≠ 0) ∧ ∀ i ∈ I, (∑ x ∈ F, a i x * d x) = 0 := by
  induction I using Finset.induction_on generalizing F a with
  | empty =>
    rw [card_empty] at h
    obtain ⟨x, hx⟩ := card_pos.mp h
    exact ⟨fun _ => 1, ⟨x, hx, one_ne_zero⟩, by simp⟩
  | insert i I hi ih =>
    rw [card_insert_of_notMem hi] at h
    by_cases pivot : ∃ x ∈ F, a i x ≠ 0
    · obtain ⟨x, hx, hp⟩ := pivot
      have lt : I.card < (F.erase x).card := by
        apply Nat.lt_of_succ_lt_succ
        change I.card + 1 < (F.erase x).card + 1
        rw [card_erase_add_one hx]
        exact h
      let b (j : ι) (z : α) := a j z * a i x - a j x * a i z
      obtain ⟨e, ⟨y, hy, hey⟩, he⟩ := ih (F.erase x) b lt
      -- Multiplying the other coordinates by the pivot avoids division.
      let d (z : α) := if z = x then -(∑ t ∈ F.erase x, a i t * e t) else a i x * e z
      have dx : d x = -(∑ t ∈ F.erase x, a i t * e t) := ite_eq_left rfl
      have tail (z : α) (hz : z ∈ F.erase x) : d z = a i x * e z :=
        ite_eq_right (mem_erase.mp hz).1
      have back (j : ι) : (∑ z ∈ F, a j z * d z) = ∑ z ∈ F.erase x, b j z * e z := by
        rw [← sum_erase_add F (fun z => a j z * d z) hx, dx, mul_neg,
          ← sub_eq_add_neg, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro z hz
        rw [tail z hz]
        simp only [b, sub_mul, mul_assoc]
      refine ⟨d, ⟨y, (mem_erase.mp hy).2, ?_⟩, ?_⟩
      · rw [tail y hy]
        exact mul_ne_zero hp hey
      · intro j hj
        rw [back]
        rcases mem_insert.mp hj with hji | hj'
        · subst j
          apply sum_eq_zero
          intro z _
          dsimp only [b]
          rw [mul_comm (a i z) (a i x), sub_self, zero_mul]
        · exact he j hj'
    · obtain ⟨d, hd, he⟩ := ih F a (Nat.lt_trans (Nat.lt_succ_self _) h)
      refine ⟨d, hd, ?_⟩
      intro j hj
      rcases mem_insert.mp hj with hji | hj'
      · subst j
        apply sum_eq_zero
        intro z hz
        have hz0 : a i z = 0 := by
          by_contra hn
          exact pivot ⟨z, hz, hn⟩
        rw [hz0, zero_mul]
      · exact he j hj'

end Sparse16
