module

public import Lemma040.RPDefs
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Heavy16.Price
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Compare all selected excesses and all omitted deficits at the very
same threshold x. A missing base guarantee at a zero column is harmless. -/
theorem pay_prefix {B F : Family} {v : Weight} {p : Rates} {d : Nat} {x : ℝ}
    (loss : Mask → Nat) (s : F ⊆ B) (nn : ∀ S ∈ B, 0 ≤ v S)
    (mn : 0 ≤ x) (inside : ∀ S ∈ F, x ≤ v S)
    (outside : ∀ S ∈ B \ F, v S ≤ x)
    (listed : ∀ S ∈ F, d ≤ cost p S)
    (paid : ∀ S ∈ B \ F, 0 < v S → d ≤ cost p S + loss S)
    (credit : F.card*d + (∑ S ∈ B \ F, loss S) ≤ ∑ S ∈ F, cost p S) :
    (∑ S ∈ B, v S) * (d : ℝ) ≤ charge B v p := by
  have c : (∑ _S ∈ F, (d : ℝ)) + (∑ S ∈ B \ F, (loss S : ℝ)) ≤
      ∑ S ∈ F, (cost p S : ℝ) := by
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum]
    exact_mod_cast credit
  have top :
      (∑ S ∈ F, (v S * (d:ℝ) + x * (cost p S : ℝ))) ≤
      ∑ S ∈ F, (v S * (cost p S : ℝ) + x * (d:ℝ)) := by
    refine sum_le_sum fun S hs => ?_
    have h : (d:ℝ) ≤ cost p S := by exact_mod_cast listed S hs
    have mul := mul_nonneg (sub_nonneg.mpr (inside S hs)) (sub_nonneg.mpr h)
    rw [sub_mul,mul_sub,mul_sub] at mul
    linarith only [mul]
  have tail : (∑ S ∈ B \ F, v S * (d:ℝ)) ≤
      ∑ S ∈ B \ F, (v S * (cost p S : ℝ) + x * (loss S : ℝ)) := by
    refine sum_le_sum fun S hs => ?_
    have hn := nn S (mem_sdiff.mp hs).1
    have e := mul_le_mul_of_nonneg_right (outside S hs) (Nat.cast_nonneg (α := ℝ) (loss S))
    rcases hn.eq_or_lt with h|h
    · rw [← h, zero_mul, zero_mul, zero_add]
      exact mul_nonneg mn (Nat.cast_nonneg _)
    · have r : (d:ℝ) ≤ (cost p S : ℝ) + loss S := by exact_mod_cast paid S hs h
      have r' := mul_le_mul_of_nonneg_left r hn
      rw [mul_add] at r'
      exact r'.trans (add_le_add le_rfl e)
  have cx := mul_le_mul_of_nonneg_left c mn
  rw [mul_add,mul_sum,mul_sum,mul_sum] at cx
  rw [sum_add_distrib,sum_add_distrib] at top
  rw [sum_add_distrib] at tail
  unfold charge
  rw [sum_mul,← sum_sdiff s,← sum_sdiff s (f := fun S => v S * (cost p S : ℝ))]
  linarith only [top,tail,cx]

/-- A surcharge on every positive row of B. -/
theorem pay_part {B : Family} {v : Weight} {p : Rates} {d ell : Nat}
    (nn : ∀ S ∈ B, 0 ≤ v S)
    (paid : ∀ S ∈ B, 0 < v S → d ≤ cost p S + ell) :
    (∑ S ∈ B, v S) * (d:ℝ) ≤ charge B v p + (∑ S ∈ B, v S) * (ell:ℝ) := by
  unfold charge
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun S hs => ?_
  rcases (nn S hs).eq_or_lt with h|h
  · simp only [← h,zero_mul,add_zero,le_refl]
  · have r : (d:ℝ) ≤ (cost p S : ℝ) + ell := by exact_mod_cast paid S hs h
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left r h.le

end Heavy16.Price
