import Problem011

open Finset LatinRectangle
open scoped BigOperators
namespace LatinTail

/-- Moving the cap below the mean costs only on long second-row pairs. -/
theorem shifted_minorant (a b h k t z : ℚ) (ht : t ≤ h+k) (hz : |z| ≤ 1) :
    -z*(a+min b h-t) + max (b-h) 0 ≤
      |a+b-t| + 2*(if h < b then max (k-a) 0 else 0) := by
  by_cases hb : h < b
  · rw [ite_eq_left hb, min_eq_right hb.le, max_eq_left (sub_nonneg.mpr hb.le)]
    have hzlo := (abs_le.mp hz).1
    have hzhi := (abs_le.mp hz).2
    have hpos : 0 ≤ 1+z := by linarith
    have htwo : 1+z ≤ 2 := by linarith
    have hcost : (1+z)*(t-h-a) ≤ 2*max (k-a) 0 := by
      calc
        _ ≤ (1+z)*max (k-a) 0 :=
          mul_le_mul_of_nonneg_left ((show t-h-a ≤ k-a by linarith).trans (le_max_left _ _)) hpos
        _ ≤ _ := mul_le_mul_of_nonneg_right htwo (le_max_right _ _)
    nlinarith only [hcost, le_abs_self (a+b-t)]
  · rw [ite_eq_right hb, min_eq_left (le_of_not_gt hb),
      max_eq_right (sub_nonpos.mpr (le_of_not_gt hb)), add_zero, mul_zero, add_zero]
    calc
      _ ≤ |-z*(a+b-t)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul, abs_neg]; simpa using
                    mul_le_mul_of_nonneg_right hz (abs_nonneg (a+b-t))

private theorem ordered_deviation {n} (L : Rectangle 2 n) :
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

theorem physical_shifted_tail {n : ℕ} (L : Rectangle 2 n) (h k : ℕ)
    (ht : center 2 n ≤ (h:ℚ)+k) :
    LatinMedian.cutEnergy n + (∑ u, ∑ v, max (rankDist (L.pos 1) u v - h) 0) ≤
      2*imbalance L + center 2 n*n + 2*(∑ u, ∑ v,
        if (h:ℚ) < rankDist (L.pos 1) u v then max ((k:ℚ)-rankDist (L.pos 0) u v) 0 else 0) := by
  let x := fun u => LatinMedian.w n (L.pos 0 u)
  have hs : ∑ u, x u = 0 :=
    (Equiv.sum_comp (L.pos 0) (LatinMedian.w n)).trans (LatinMedian.sum_w n)
  have hp (u v) := shifted_minorant (rankDist (L.pos 0) u v) (rankDist (L.pos 1) u v) h k
      (center 2 n) (x u*x v) ht (by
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
  rw [ordered_deviation] at hsum
  linarith [capped_nonneg (L.pos 1) x hs h]

end LatinTail
