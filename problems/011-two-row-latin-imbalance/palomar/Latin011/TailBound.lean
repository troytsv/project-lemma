module

public import Latin011.Capped

@[expose] public section

/-! Truncated second-row distances and their positive residual in the physical imbalance. -/
open Finset
open scoped BigOperators
open LatinRectangle
namespace LatinTail

theorem signed_tail (a b h t z : ℚ) (ha : 0 ≤ a) (ht : t ≤ h) (hz : |z| ≤ 1) :
    -z * (a+min b h-t) + max (b-h) 0 ≤ |a+b-t| := by
  rcases le_total b h with hb | hb
  · rw [min_eq_left hb, max_eq_right (sub_nonpos.mpr hb), add_zero]
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_neg]
    simpa using mul_le_mul_of_nonneg_right hz (abs_nonneg (a+b-t))
  · rw [min_eq_right hb, max_eq_left (sub_nonneg.mpr hb), abs_of_nonneg (by linarith)]
    have m := mul_le_mul_of_nonneg_right (abs_le.mp hz).1 (by linarith : 0 ≤ a+h-t)
    linarith

private theorem abs_sum {n} (L : Rectangle 2 n) :
    (∑ u, ∑ v, |distance L u v - center 2 n|) = 2*imbalance L + center 2 n*n := by
  let f (i j : Fin n) := |distance L i j - center 2 n|
  let small (i j : Fin n) := if i<j then f i j else 0
  have e (i j) : f i j = small i j + small j i + (if i=j then center 2 n else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [small,h,ne_of_lt h,not_lt_of_ge h.le]
    · simp [small,f,distance,abs_of_nonneg (show 0 ≤ center 2 n by unfold center; positivity)]
    · simp [small,h,ne_of_gt h,not_lt_of_ge h.le,f,distance_symm L i j]
  change (∑ u, ∑ v, f u v) = 2*(∑ i, ∑ j, small i j) + _
  simp_rw [e, sum_add_distrib]
  rw [sum_comm (f := fun u v => small v u)]
  simp
  ring

theorem physical_tail {n : ℕ} (L : Rectangle 2 n) (h : ℕ) (hh : center 2 n ≤ h) :
    LatinMedian.cutEnergy n +
      (∑ u, ∑ v, max (rankDist (L.pos 1) u v - h) 0) ≤
    2*imbalance L + center 2 n*n := by
  let x := fun u => LatinMedian.w n (L.pos 0 u)
  have hs : ∑ u, x u = 0 :=
    (Equiv.sum_comp (L.pos 0) (LatinMedian.w n)).trans (LatinMedian.sum_w n)
  have hp (u v) := signed_tail (rankDist (L.pos 0) u v) (rankDist (L.pos 1) u v) h
      (center 2 n) (x u*x v) (abs_nonneg _) hh (by
        rw [abs_mul]; simpa using mul_le_mul (LatinMedian.abs_w_le_one n (L.pos 0 u))
          (LatinMedian.abs_w_le_one n (L.pos 0 v)) (abs_nonneg _) zero_le_one)
  have hsum := sum_le_sum (s := univ) (fun u _ => sum_le_sum (s := univ) (fun v _ => hp u v))
  have e (u v) : -(x u*x v)*(rankDist (L.pos 0) u v +
      min (rankDist (L.pos 1) u v) h - center 2 n) =
      -(x u*x v*rankDist (L.pos 0) u v) -
      x u*x v*min (rankDist (L.pos 1) u v) h + x u*(x v*center 2 n) := by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib] at hsum
  simp only [sum_neg_distrib, ← mul_sum, ← sum_mul, hs, zero_mul, mul_zero, sum_const_zero,
    add_zero] at hsum
  have e0 : -(∑ u, ∑ v, x u*x v*rankDist (L.pos 0) u v) = LatinMedian.cutEnergy n :=
    LatinMedian.energy_pullback (L.pos 0)
  rw [e0] at hsum
  have dc (u v) : rankDist (L.pos 0) u v + rankDist (L.pos 1) u v = distance L u v := by
    simp [rankDist,distance,Fin.sum_univ_two]
  simp_rw [dc] at hsum
  rw [abs_sum] at hsum
  linarith [capped_nonneg (L.pos 1) x hs h]

end LatinTail
