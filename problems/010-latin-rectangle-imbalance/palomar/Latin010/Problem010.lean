module

public import Latin010.Rectangle
public import Latin010.CutEnergy

@[expose] public section

/-! A finite lower bound and a uniform asymptotic constant for fixed positive row count. -/
open scoped BigOperators
namespace LatinRectangle

theorem finite_lower_bound {k n : ℕ} (hk : 0 < k) (L : Rectangle k n) :
    (n : ℚ)^3 - n - 2 * k * n * ((n : ℚ) + 1) ≤ 12 * imbalance L := by
  let first : Fin k := ⟨0, hk⟩
  let w : Fin n → ℚ := fun u => LatinMedian.w n (L.pos first u)
  have hs : ∑ u, w u = 0 := by
    unfold w
    exact (Equiv.sum_comp (L.pos first) (LatinMedian.w n)).trans (LatinMedian.sum_w n)
  have hb (u) : |w u| ≤ 1 := LatinMedian.abs_w_le_one _ _
  have row := Finset.single_le_sum
    (f := fun i : Fin k => LatinMedian.energy w (L.pos i))
    (fun i _ => LatinMedian.energy_nonneg w (L.pos i) hs) (Finset.mem_univ first)
  have first_eq : LatinMedian.energy w (L.pos first) = LatinMedian.cutEnergy n :=
    LatinMedian.energy_pullback (L.pos first)
  rw [first_eq] at row
  have all_rows : ∑ i, LatinMedian.energy w (L.pos i) =
      -(∑ u, ∑ v, w u * w v * distance L u v) := by
    unfold LatinMedian.energy distance
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
  rw [all_rows] at row
  have dual := signed_bound L w hs hb
  have lower := LatinMedian.cutEnergy_lower n
  unfold center at dual
  linarith

theorem asymptotic_lower_bound (k : ℕ) (hk : 0 < k) (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : Rectangle k n,
      (1/12 - ε) * (n : ℚ)^3 ≤ imbalance L := by
  obtain ⟨a, ha⟩ := exists_nat_gt ((1 + 4 * (k : ℚ)) / (12 * ε))
  refine ⟨a+1, ?_⟩
  intro n hn L
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have han : (a : ℚ) ≤ n := by exact_mod_cast (show a ≤ n by omega)
  have hbudget := (div_lt_iff₀ (by positivity : 0 < 12 * ε)).mp (ha.trans_le han)
  have hcost := mul_le_mul_of_nonneg_right hbudget.le (sq_nonneg (n : ℚ))
  have hsmall : (n : ℚ) ≤ n^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (show 0 ≤ (n : ℚ) by positivity)]
  have hm := mul_le_mul_of_nonneg_left hsmall (show (0 : ℚ) ≤ 2 * k by positivity)
  nlinarith [finite_lower_bound hk L]

end LatinRectangle
