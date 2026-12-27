module

public import Lemma036.LimitPair

@[expose] public section

open Finset LatinGrid LatinRectangle
noncomputable section
namespace LatinLimit
variable {n N k s : ℕ}

theorem raw_nonnegative (P : Layout k N) : 0 ≤ raw P := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem mean_rectangle [NeZero N] (hk : 2 ≤ k) (hkn : k ≤ n) (P : Layout k N)
    (hs : 0 < s) (hn : n ≤ s^2) :
    2 * avg (fun g => imbalance (paint hk hkn P g)) ≤
      n*((n:ℚ)-1)*(n/(N:ℚ)*(2*raw P/N^2) + k*((s:ℚ)+4*k+3+2*(n/(N:ℚ)))) := by
  change 2 * avg (fun g => raw (paint hk hkn P g).pos) ≤ _
  rw [← ave_mul,← ordered_count]
  conv_lhs => simp only [off_diagonal, ave_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h : x = y
  · simp only [h,ite_true,ave_const,le_refl]
  · simpa only [h,ite_false] using pair_estimate hk hkn P h hs hn

/-- Any parent consisting of row permutations suffices, including a Latin
parent. The child is always a genuine Latin rectangle. -/
theorem finite_rational (hk : 2 ≤ k) (hkn : k ≤ n) (hN : 0 < N) (P : Layout k N)
    (hs : 0 < s) (hn : n ≤ s^2) :
    ∃ B : Rectangle k n, imbalance B/(n:ℚ)^3 ≤ raw P/(N:ℚ)^3 +
      k*((s:ℚ)+4*k+3)/(2*n) + k/(N:ℚ) := by
  let : NeZero N := ⟨hN.ne'⟩
  have hn₀ : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN₀ : (0:ℚ) < N := by exact_mod_cast hN
  let A := n/(N:ℚ)*(2*raw P/N^2) + k*((s:ℚ)+4*k+3+2*(n/(N:ℚ)))
  have h0 : 0 ≤ A := by
    have := raw_nonnegative P
    unfold A
    positivity
  obtain ⟨g,hg⟩ := ave_has (fun g => imbalance (paint hk hkn P g))
  refine ⟨paint hk hkn P g, ?_⟩
  have hb : 2 * imbalance (paint hk hkn P g) ≤ (n:ℚ)^2 * A := by
    refine (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℚ) ≤ 2)).trans
      ((mean_rectangle hk hkn P hs hn).trans ?_)
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hn₀]) h0
  apply (div_le_iff₀ (by positivity : (0:ℚ) < n^3)).mpr
  have eq : (raw P/(N:ℚ)^3 + k*((s:ℚ)+4*k+3)/(2*n) + k/(N:ℚ)) * (n:ℚ)^3 =
      (n:ℚ)^2 * A / 2 := by
    unfold A
    field_simp
    ring
  rw [eq]
  linarith only [hb]

end LatinLimit
end
