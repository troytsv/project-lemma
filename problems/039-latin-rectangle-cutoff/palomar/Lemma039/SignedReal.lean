module

public import Lemma039.RealCuts
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! Real-weight version of the signed bound in Project Lemma 010,
`Rectangle.lean` and `Problem010.lean`. Retain the exact squared norm on the diagonal. -/

open Finset

namespace LatinFloor
noncomputable section

open LatinRectangle

private theorem unordered_real {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ u v, f u v = f v u) :
    (∑ u, ∑ v, if u = v then 0 else f u v) =
      2 * ∑ u, ∑ v, if u < v then f u v else 0 := by
  have h (u v : Fin n) : (if u = v then 0 else f u v) =
      (if u < v then f u v else 0) + (if v < u then f v u else 0) := by
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_ge h.le, hs u v]
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v : Fin n => if v < u then f v u else 0)]
  ring

theorem signed_real {k n : ℕ} (R : LatinRectangle.Rectangle k n) (x : Fin n → ℝ)
    (hz : ∑ i, x i = 0) (hb : ∀ i, |x i| ≤ 1) :
    (∑ r, energy x (R.pos r)) ≤ 2 * (LatinRectangle.imbalance R : ℝ) +
      (k : ℝ) * ((n : ℝ) + 1) / 3 * ∑ i, (x i)^2 := by
  let d (u v : Fin n) : ℝ := distance R u v
  let c : ℝ := center k n
  have dsymm (u v) : d u v = d v u := by
    have h : distance R u v = distance R v u := by
      unfold distance
      exact Finset.sum_congr rfl (fun _ _ => abs_sub_comm _ _)
    exact congrArg (fun z : ℚ => (z : ℝ)) h
  have dself (u) : d u u = 0 := by simp [d, distance]
  have hc : c = (k : ℝ) * ((n : ℝ) + 1) / 3 := by simp [c, center]
  have score : (∑ u, ∑ v, if u < v then |d u v - c| else 0) =
      (imbalance R : ℝ) := by
    simp only [imbalance, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : u < v <;> simp [h, d, c]
  have diag : (∑ u, ∑ v : Fin n, if u = v then c * (x u)^2 else 0) =
      c * ∑ u, (x u)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp
  have all_rows : (∑ r, energy x (R.pos r)) =
      -(∑ u, ∑ v, x u * x v * d u v) := by
    unfold energy d distance
    simp only [Rat.cast_sum, Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
  have hxx (u v) : |x u * x v| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (hb u) (hb v) (abs_nonneg _) zero_le_one
  have point (u v) : -(x u * x v) * (d u v - c) ≤
      (if u = v then 0 else |d u v - c|) +
      (if u = v then c * (x u)^2 else 0) := by
    by_cases h : u = v
    · subst v
      rw [ite_eq_left rfl, ite_eq_left rfl, dself]
      exact le_of_eq (by ring)
    · simp only [ite_eq_right h, add_zero]
      apply le_trans (le_abs_self _)
      rw [abs_mul, abs_neg]
      simpa using mul_le_mul_of_nonneg_right (hxx u v) (abs_nonneg (d u v - c))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun v _ => point u v))
  have heq (u v) : -(x u * x v) * (d u v - c) =
      -(x u * x v * d u v) + x u * (x v * c) := by ring
  simp_rw [heq, Finset.sum_add_distrib] at hh
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hz, zero_mul,
    mul_zero, Finset.sum_const_zero, add_zero] at hh
  rw [unordered_real (fun u v => |d u v - c|) (fun u v => by rw [dsymm u v]),
    score, diag, hc] at hh
  rw [all_rows]
  exact hh

end
end LatinFloor
