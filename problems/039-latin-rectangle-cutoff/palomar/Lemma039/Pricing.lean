module

public import Lemma039.Copies

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {m p : ℕ} [NeZero m] {S : Finset (H m)}

theorem collision_count (S : Finset (H m)) :
    ((univ : Finset (Copies S × Copies S)).filter fun q =>
      q.1 ≠ q.2 ∧ forgetCopy S q.1 = forgetCopy S q.2).card = 2*S.card := by
  have h := collision_total S
  simp only [collision_bit] at h
  have t : ((↑((univ : Finset (Copies S × Copies S)).filter fun q =>
      q.1 ≠ q.2 ∧ forgetCopy S q.1 = forgetCopy S q.2).card) : ℝ) = 2*(S.card:ℝ) := by
    rw [natCast_card_filter, Fintype.sum_prod_type]
    exact h
  exact_mod_cast t

/-- Number of affected ordered pairs. The total weight, counting a double
    hit twice at a self-opposite class, is always exactly 4D. -/
theorem affected_count (hs : Stable Neg.neg S) :
    ((univ : Finset (Copies S × Copies S)).filter fun q =>
      mismatch (copyNeg hs) (forgetCopy S) q.1 q.2 ≠ 0).card ≤ 4*S.card := by
  have h : ((↑((univ : Finset (Copies S × Copies S)).filter fun q =>
      mismatch (copyNeg hs) (forgetCopy S) q.1 q.2 ≠ 0).card) : ℝ) ≤ 4*(S.card:ℝ) := by
    rw [natCast_card_filter, Fintype.sum_prod_type, ← copy_defect_total hs]
    refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
    rcases defect_three (copy_phase hs) a c with h|h|h <;> rw [h] <;> norm_num
  exact_mod_cast h

theorem total_defect_abs (hs : Stable Neg.neg S) (hp : 1 < p) :
    ∑ a : Copies S, ∑ c, |mismatch (copyNeg hs) (forgetCopy S) a c / (3*width p)| =
      4*(S.card:ℝ)/(3*width p) := by
  have he (a c : Copies S) :
      |mismatch (copyNeg hs) (forgetCopy S) a c / (3*width p)| =
        mismatch (copyNeg hs) (forgetCopy S) a c / (3*width p) := by
    apply abs_of_nonneg
    apply div_nonneg _ (mul_pos (by norm_num) (width_pos hp)).le
    rcases defect_three (copy_phase hs) a c with h|h|h <;> rw [h] <;> norm_num
  simp only [he]
  simp only [div_eq_mul_inv,← sum_mul,copy_defect_total hs]

/-- Finite accounting only. Charge every base pair for the regular defect
    and one full unit on cross-copy collisions at equal bases. The cost
    is scaled by k/2 and divided by the number of ordered label pairs. -/
theorem copy_price [Fact p.Prime] {T : Finset (ZMod p)} (hT : Transversal T)
    (hs : Stable Neg.neg S) :
    ((rows m T).card:ℝ)/2 *
      ((T.card:ℝ)^2 * (∑ a : Copies S, ∑ c, |mismatch (copyNeg hs) (forgetCopy S) a c /
        (3*width p)|) + T.card * (∑ a : Copies S, ∑ c, collision (forgetCopy S) a c)) /
      ((symbols (Copies S) T).card:ℝ)^2 =
    4 * (B m:ℝ) * S.card / (3*((m:ℝ)^2 + S.card)^2) := by
  rw [total_defect_abs hs (Fact.out : p.Prime).one_lt, collision_total,
    row_count, symbol_count, card_copies, ← hT.real_card]
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have hc : (0:ℝ) < (m:ℝ)^2 + S.card := by positivity
  have ht : (0:ℝ) < T.card := by exact_mod_cast hT.positive
  push_cast
  field_simp
  ring

end LatinPhase
end
