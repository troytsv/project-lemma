module

public import Lemma039.Labels

@[expose] public section

open Finset LatinPhase

namespace LatinRef

/-- Completing the field is valid after summing over all primitive phases.
The test function itself need not satisfy any symmetry. -/
theorem pairRows {m p : ℕ} [NeZero m] [Fact p.Prime]
    {T : Finset (ZMod p)} {x : ZMod p} (hT : Transversal T) (hx : x ∈ T)
    (a : H m) (f : ℝ → ℝ) :
    2 * (∑ r ∈ rows m T, f (score (theta r.1 a) (r.2 * x))) =
      ∑ b ∈ L m, ∑ s ∈ LatinPhase.star p, f (score (theta b a) s) := by
  let g (j : ZMod p) := ∑ b ∈ L m, f (score (theta b a) (j * x))
  have he (j : ZMod p) : g (-j) = g j := by
    unfold g
    rw [← sum_L_neg (fun b => f (score (theta b a) (-j * x))), neg_mul]
    exact sum_congr rfl fun b _ => congrArg f (neg_score b a (j * x))
  rw [rows, sum_product, sum_comm, hT.sum_even g he]
  unfold g
  rw [sum_comm]
  exact sum_congr rfl fun b _ =>
    sum_star_mul (hT.ne_zero hx) (fun s => f (score (theta b a) s))

end LatinRef
