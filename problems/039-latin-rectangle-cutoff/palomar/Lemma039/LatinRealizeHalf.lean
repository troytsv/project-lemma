module

public import Lemma039.LatinRealizePhase

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize

variable {E : Type*} [Fintype E] {m p : ℕ} [NeZero m] [Fact p.Prime]

def block (T : Finset (ZMod p)) (z : E → H m) (g : E → ℝ → ℝ)
    (q : H m × ZMod p) (u : E × ZMod p) : ℝ :=
  ((symbols E T).filter fun v => rowKey z g q v = rowKey z g q u).card

def fullBlock (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (u : E × ZMod p) : ℝ :=
  ((symbols E (LatinPhase.star p)).filter fun v =>
    key z g b v.1 v.2 = key z g b u.1 u.2).card

/-- Count the whole tie, including the label itself when it is present.
    Only the row multiplier needs to belong to the transversal. -/
theorem twice_block {τ : E → E} {z : E → H m} {g : E → ℝ → ℝ}
    {T : Finset (ZMod p)} {j : ZMod p}
    (h : Compatible τ z g) (hT : Transversal T) (hj : j ∈ T)
    (b : H m) (a : E) (x : ZMod p) :
    2 * block T z g (b,j) (a,x) = fullBlock z g b (a,j*x) := by
  conv_rhs => rw [fullBlock, natCast_card_filter, symbols, sum_product]
  rw [block, natCast_card_filter]
  exact h.half_pool hT hj b (fun y => if y = key z g b a (j*x) then (1:ℝ) else 0)

end LatinRealize
