module

public import Latin011.Median

@[expose] public section

/-! Positions of symbols in a Latin rectangle and its Li–Ganesh unordered-pair imbalance. -/
open scoped BigOperators
namespace LatinRectangle

structure Rectangle (k n : ℕ) where
  pos : Fin k → Equiv.Perm (Fin n)
  distinctColumns : ∀ u, Function.Injective (fun i => pos i u)

def distance {k n} (L : Rectangle k n) (u v : Fin n) : ℚ :=
  ∑ i, |((L.pos i u).val : ℚ) - (L.pos i v).val|

def center (k n : ℕ) : ℚ := k * ((n : ℚ) + 1) / 3

def imbalance {k n} (L : Rectangle k n) : ℚ :=
  ∑ u, ∑ v, if u < v then |distance L u v - center k n| else 0

theorem distance_symm {k n} (L : Rectangle k n) (u v : Fin n) :
    distance L u v = distance L v u := by
  unfold distance
  exact Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _)

private theorem unordered {n : ℕ} (f : Fin n → Fin n → ℚ) (hs : ∀ u v, f u v = f v u) :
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

theorem signed_bound {k n} (L : Rectangle k n) (w : Fin n → ℚ)
    (hs : ∑ u, w u = 0) (hb : ∀ u, |w u| ≤ 1) :
    -(∑ u, ∑ v, w u * w v * distance L u v) ≤
      2 * imbalance L + center k n * n := by
  have hc : 0 ≤ center k n := by unfold center; positivity
  have hww (u v) : |w u * w v| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (hb u) (hb v) (abs_nonneg _) zero_le_one
  have point (u v) : -(w u * w v) * (distance L u v - center k n) ≤
      (if u = v then 0 else |distance L u v - center k n|) +
      (if u = v then center k n else 0) := by
    by_cases h : u = v
    · subst v
      simp only [distance, sub_self, abs_zero, Finset.sum_const_zero, zero_sub,
        neg_mul_neg]
      exact le_trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hww u u)) hc)
        (by simp)
    · simp only [ite_eq_right h, add_zero]
      apply le_trans (le_abs_self _)
      rw [abs_mul, abs_neg]
      simpa using mul_le_mul_of_nonneg_right (hww u v) (abs_nonneg (distance L u v - center k n))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun v _ => point u v))
  have heq (u v) : -(w u * w v) * (distance L u v - center k n) =
      -(w u * w v * distance L u v) + w u * (w v * center k n) := by ring
  simp_rw [heq, Finset.sum_add_distrib] at hh
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs, zero_mul,
    mul_zero, Finset.sum_const_zero, add_zero] at hh
  rw [unordered _ (fun u v => by rw [distance_symm L u v])] at hh
  simpa [imbalance, mul_comm (center k n)] using hh

end LatinRectangle
