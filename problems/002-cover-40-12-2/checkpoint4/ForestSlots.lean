import Mathlib.Tactic

/-! Arithmetic form of the forest charge for blocks with at least eight
common points. The reduction from a covering to the charge is in EXCHANGES.md. -/
open Finset

namespace CoverForty

theorem heavy_forest_slots {H : Type} [Fintype H]
    (n edges : ℤ) (rank slots : H → ℤ)
    (card : (Fintype.card H : ℤ) = 40 - n)
    (total : ∑ i, rank i = 180 - 4*n)
    (bounds : ∀ i, 5 ≤ rank i ∧ 7*slots i ≤ 11*rank i - 39)
    (charge : 8*edges ≤ ∑ i, slots i) :
    edges ≤ 5 ∧ (20 < n → edges ≤ 4) := by
  classical
  have each (i : H) : slots i ≤ 2*rank i-8 := by
    obtain ⟨h,h'⟩ := bounds i
    omega
  have totalCap : (∑ i, (2*rank i-8)) = 40 := by
    rw [sum_sub_distrib, ← mul_sum, total]
    simp [card]
    ring
  have upper := sum_le_sum (s := (univ : Finset H)) (fun i _ => each i)
  rw [totalCap] at upper
  refine ⟨by omega, ?_⟩
  intro h
  have large : ∃ i, 5 < rank i := by
    by_contra! nh
    have eqr (i : H) : rank i = 5 := by have := (bounds i).1; exact le_antisymm (nh i) this
    simp [eqr, card] at total
    omega
  obtain ⟨j,hj⟩ := large
  have strict : slots j < 2*rank j-8 := by have := (bounds j).2; omega
  have lt := sum_lt_sum (s := (univ : Finset H)) (fun i _ => each i)
    ⟨j, mem_univ j, strict⟩
  rw [totalCap] at lt
  omega

#print axioms heavy_forest_slots

/-- Combine the earlier centered-Gram inequality with the forest bound and
the computationally established upper bound of one doubled type. -/
theorem population_after_duplicate_bound (n d x y : ℤ)
    (d0 : 0 ≤ d) (d1 : d ≤ 1) (heavy : x ≤ d)
    (forest : 20 < n → x+y ≤ 4)
    (gram : 961*n*n - 20370*n ≤ 6300*(2*x+y) + 18900*d) :
    n ≤ 23 ∧ (n = 23 → d = 1) := by
  constructor
  · by_contra! h
    have hn : 24 ≤ n := by omega
    have he := forest (by omega)
    have hprod := mul_nonneg (show 0 ≤ n-24 by omega) (show 0 ≤ 961*n+2694 by omega)
    nlinarith
  · rintro rfl
    have he := forest (by decide)
    omega

#print axioms population_after_duplicate_bound
end CoverForty
