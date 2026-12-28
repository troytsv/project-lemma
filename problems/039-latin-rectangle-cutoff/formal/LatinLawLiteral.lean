import Population

open Finset LatinPhase
noncomputable section
namespace LatinLaw.Literal

universe u v
variable {I : Type u} {E : Type v} [Fintype I] [Fintype E] [DecidableEq E]
  {m p : ℕ} [NeZero m]

/-- A single draw gives every key in the row. Self-comparisons earn half
    credit in each position. Only the outer pair sum excludes the diagonal. -/
def actual (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ)
    (T : Finset (ZMod p)) : ℝ :=
  let Q := L m ×ˢ T
  let A := (univ : Finset E) ×ˢ T
  let k : ℝ := Q.card
  let n : ℝ := A.card
  let value (q : H m × ZMod p) (i : I) (a : E × ZMod p) :=
    g i a.1 (score (theta q.1 (z a.1)) (q.2 * a.2))
  let pos (q : H m × ZMod p) (i : I) (a : E × ZMod p) :=
    (∑ c ∈ A, if value q i c < value q i a then (1 : ℝ)
      else if value q i c = value q i a then 1 / 2 else 0) / n
  k / (2 * n^2) * (∑ a ∈ A, ∑ c ∈ A, if a = c then 0 else
    |(∑ q ∈ Q, ∑ i, μ.w i * |pos q i a - pos q i c|) / k - (n + 1) / (3 * n)|)

private theorem scale (k n s : ℝ) : k / (2 * n^2) * s = k / 2 * s / n^2 := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem actual_eq [Fact p.Prime] (μ : Law I) (z : E → H m)
    (g : I → E → ℝ → ℝ) (T : Finset (ZMod p)) :
    actual μ z g T = midBill μ z g T :=
  scale (rows m T).card (symbols E T).card
    (∑ a ∈ symbols E T, ∑ c ∈ symbols E T, pairDeviation μ z g T a c)

end LatinLaw.Literal
end
