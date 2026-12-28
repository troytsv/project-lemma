module

public import Lemma039.LatinBTCount
public import Lemma039.LatinBTDet

@[expose] public section

open Finset LatinPhase
namespace LatinBetween

theorem det_weight {m : ℕ} [NeZero m] {b : H m} (hb : b ∈ L m) :
    (∑ c ∈ L m, 1 / (ord (det b c) : ℝ)^4) ≤ 2*(m:ℝ) := by
  calc
    _ ≤ ∑ c : H m, 1 / (ord (det b c) : ℝ)^4 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = (m:ℝ) * ∑ w : ZMod m, 1 / (ord w : ℝ)^4 :=
      det_sum hb (fun w => 1 / (ord w : ℝ)^4)
    _ ≤ _ := by rw [mul_comm (2:ℝ)]; exact mul_le_mul_of_nonneg_left (weight_sum m) (by positivity)

end LatinBetween
