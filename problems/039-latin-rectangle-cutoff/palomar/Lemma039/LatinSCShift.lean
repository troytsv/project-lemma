module

public import Lemma039.LatinSCVariance

@[expose] public section

open Finset
noncomputable section
namespace LatinStrict

variable {p : ℕ} [Fact p.Prime]

theorem aff_nonneg (K V : Finset (ZMod p)) (r t : ZMod p) : 0 ≤ affCount K V r t :=
  sum_nonneg fun _ _ => by split <;> norm_num

omit [Fact p.Prime] in
theorem mean_nonneg (K V : Finset (ZMod p)) : 0 ≤ mean K V := by
  unfold mean density
  positivity

/-- Short additive shifts of the target, full-field slopes.
    Only the nonnegative squared deviations are extended to the full field. -/
theorem short_shift (K V U W : Finset (ZMod p)) (nw : 0 < W.card)
    (hw : ∀ s ∈ V, ∀ t ∈ W, s+t ∈ U) :
    (∑ r : ZMod p, (affCount K V r 0)^2) ≤
      p*(2*(mean K U)^2 + 2*((p:ℝ)/W.card)*mean K U) := by
  have pos : 0 < (W.card:ℝ) := by exact_mod_cast nw
  let μ := mean K U
  have h (r : ZMod p) (t : ZMod p) (ht : t ∈ W) :
      (affCount K V r 0)^2 ≤ 2*μ^2 + 2*(affCount K U r t-μ)^2 := by
    have l : affCount K V r 0 ≤ affCount K U r t := by
      refine sum_le_sum fun v _ => ?_
      rw [add_zero]
      split
      · rename_i hv
        rw [ite_eq_left (hw _ hv t ht)]
      · split <;> norm_num
    refine (pow_le_pow_left₀ (aff_nonneg _ _ _ _) l 2).trans ?_
    linarith only [sq_nonneg (affCount K U r t - 2*μ)]
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = ∑ r : ZMod p, ∑ _t ∈ W, (affCount K V r 0)^2 := by
      rw [mul_sum]
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ ∑ r : ZMod p, ∑ t ∈ W, (2*μ^2 + 2*(affCount K U r t-μ)^2) :=
      sum_le_sum fun r _ => sum_le_sum fun t ht => h r t ht
    _ = p*(W.card:ℝ)*(2*μ^2)+2*(∑ r : ZMod p, ∑ t ∈ W, (affCount K U r t-μ)^2) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ZMod.card, ← mul_sum]
      ring
    _ ≤ p*(W.card:ℝ)*(2*μ^2)+2*(∑ r : ZMod p, ∑ t : ZMod p, (affCount K U r t-μ)^2) := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => ?_) (by norm_num))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = p*(W.card:ℝ)*(2*μ^2)+2*((p:ℝ)^2 * μ * (1-density U)) := by
      unfold μ
      rw [variance]
    _ ≤ p*(W.card:ℝ)*(2*μ^2)+2*((p:ℝ)^2 * μ) := by
      have hm : 0 ≤ μ := mean_nonneg _ _
      have hd : 0 ≤ density U := by unfold density; positivity
      linarith only [show 0 ≤ (p:ℝ)^2 * μ * density U by positivity]
    _ = _ := by
      unfold μ
      field_simp

end LatinStrict
end
