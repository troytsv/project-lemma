module

public import Latin011.Problem010
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! Capping rank distance preserves negative type. The overlap of two aligned
length-h intervals realizes the triangular kernel as a Gram matrix. -/
open scoped BigOperators
open Finset
namespace LatinTail

def rankDist {n : ℕ} (p : Equiv.Perm (Fin n)) (u v : Fin n) : ℚ :=
  |((p u).val : ℚ) - (p v).val|

def window (a h t : ℕ) : ℚ := if t ∈ Ico a (a+h) then 1 else 0

private theorem overlap {n : ℕ} (a b : Fin n) (h : ℕ) :
    (∑ t ∈ range (n+h), window a h t * window b h t) =
      (h : ℚ) - min |(a.val : ℚ) - b.val| h := by
  let s := Ico a.val (a.val+h) ∩ Ico b.val (b.val+h)
  have sub : s ⊆ range (n+h) := by
    intro t ht
    exact mem_range.mpr (by have := (mem_Ico.mp (mem_inter.mp ht).1).2; omega)
  have e (t) : window a h t * window b h t = if t ∈ s then 1 else 0 := by
    by_cases ha : t ∈ Ico a.val (a.val+h) <;> by_cases hb : t ∈ Ico b.val (b.val+h) <;>
      simp [window, s, ha, hb]
  simp_rw [e]
  rw [← sum_filter]
  have set_eq : (range (n+h)).filter (fun t => t ∈ s) = s := by ext t; simp; exact fun ht => mem_range.mp (sub ht)
  rw [set_eq, sum_const, nsmul_eq_mul, mul_one]
  unfold s
  rw [Ico_inter_Ico, Nat.card_Ico]
  rcases le_total a.val b.val with hab | hba
  · rw [max_eq_right hab, min_eq_left (Nat.add_le_add_right hab h), abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))]
    by_cases hclose : b.val ≤ a.val+h
    · rw [Nat.cast_sub hclose, min_eq_left (by linarith [show (b.val : ℚ) ≤ a.val+h by exact_mod_cast hclose])]
      push_cast; ring
    · rw [Nat.sub_eq_zero_of_le (by omega), min_eq_right (by linarith [show (a.val : ℚ)+h ≤ b.val by exact_mod_cast (show a.val+h ≤ b.val by omega)])]
      simp
  · rw [max_eq_left hba, min_eq_right (Nat.add_le_add_right hba h), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]
    by_cases hclose : a.val ≤ b.val+h
    · rw [Nat.cast_sub hclose, min_eq_left (by linarith [show (a.val : ℚ) ≤ b.val+h by exact_mod_cast hclose])]
      push_cast; ring
    · rw [Nat.sub_eq_zero_of_le (by omega), min_eq_right (by linarith [show (b.val : ℚ)+h ≤ a.val by exact_mod_cast (show b.val+h ≤ a.val by omega)])]
      simp

theorem capped_nonneg {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n → ℚ)
    (hs : ∑ i, x i = 0) (h : ℕ) :
    0 ≤ -(∑ i, ∑ j, x i*x j*min (rankDist p i j) h) := by
  have e (i j : Fin n) : x i*x j*min (rankDist p i j) h =
      x i*(x j*h) - ∑ t ∈ range (n+h),
         (x i*window (p i) h t)*(x j*window (p j) h t) := by
    have eq : (∑ t ∈ range (n+h), (x i*window (p i) h t)*(x j*window (p j) h t)) =
        (x i*x j) * ∑ t ∈ range (n+h), window (p i) h t * window (p j) h t := by
      rw [mul_sum]; apply sum_congr rfl; intro t _; ring
    rw [eq, overlap]; unfold rankDist; ring
  simp_rw [e, sum_sub_distrib]
  simp only [← mul_sum, ← sum_mul, hs, zero_mul, mul_zero, sum_const_zero, zero_sub, neg_neg]
  simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := range (n+h))]
  apply sum_nonneg
  intro t _
  simp_rw [← mul_sum]
  rw [← sum_mul]
  exact mul_self_nonneg _

end LatinTail
