module

public import Lemma039.Population

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinLaw

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E] {m p : ℕ}

/-- Ordered pairs of distinct classes with the same phase, including both
    orders even when a phase occurs more than twice. -/
theorem alias_count (z : E → H m) :
    (∑ a, ∑ c, collision z a c) =
      ((((univ : Finset E) ×ˢ univ).filter
        (fun ac : E × E => ac.1 ≠ ac.2 ∧ z ac.1 = z ac.2)).card : ℝ) := by
  calc
    _ = ∑ ac ∈ (univ : Finset E) ×ˢ (univ : Finset E),
        (if ac.1 ≠ ac.2 ∧ z ac.1 = z ac.2 then (1 : ℝ) else 0) := by
      rw [sum_product]
      simp only [collision_bit]
    _ = _ := by
      rw [← sum_filter]
      simp

variable [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}
  {μ : Law I} {z : E → H m} {g : I → E → ℝ → ℝ} {τ : E → E}
  {ρ u v : ℝ}

/-- Only in the padded upper bound with t² regular pairs do the regular and
    equal-base alias terms coincide after summing. No injectivity is required. -/
theorem alias_bill [Nonempty E] (h : Estimates p τ z μ g ρ u v)
    (ht : Function.Involutive τ) (hp : 5 ≤ p) (hT : Transversal T) :
    midBill μ z g T ≤ ((rows m T).card : ℝ)/2 *
      allowance p (symbols E T).card ρ u v +
      (B m : ℝ) * (∑ a, ∑ c, collision z a c) / (3 * (Fintype.card E : ℝ)^2) := by
  have H := h.all_pairs hp hT
  rw [defect_total ht h.phase] at H
  rw [midBill]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity))
    (sq_nonneg _)).trans ?_
  rw [row_count, symbol_count, ← hT.real_card]
  have hc : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard : 0 < (T.card : ℝ) := by exact_mod_cast hT.positive
  push_cast
  apply le_of_eq
  field_simp
  ring

end LatinLaw
end
