module

public import Lemma039.LatinSCCov

@[expose] public section

open Finset
noncomputable section
namespace LatinStrict

variable {p : ℕ} [Fact p.Prime]

private theorem diag_cov (V : Finset (ZMod p)) (v : ZMod p) :
    (∑ r : ZMod p, ∑ t : ZMod p,
      ((if r*v+t ∈ V then (1:ℝ) else 0) - density V) *
      ((if r*v+t ∈ V then (1:ℝ) else 0) - density V)) =
    (p:ℝ)^2 * density V * (1-density V) := by
  let f (y : ZMod p) := (if y ∈ V then (1:ℝ) else 0) - density V
  have hf : (∑ y, f y) = 0 := mark_zero V
  have hh (r : ZMod p) : (∑ t, f (r*v+t) * f (r*v+t)) =
      (p:ℝ) * (density V * (1-density V)) := by
    calc
      _ = ∑ t, f t * f t := Equiv.sum_comp (Equiv.addLeft (r*v)) (fun y => f y * f y)
      _ = ∑ y : ZMod p, ((1-2*density V)*f y + density V*(1-density V)) := by
        refine sum_congr rfl fun y _ => ?_
        unfold f
        split <;> ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hf, mul_zero, zero_add, sum_const,
        card_univ, ZMod.card, nsmul_eq_mul]
  change (∑ r, ∑ t, f (r*v+t)*f (r*v+t)) = _
  simp only [hh, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

private theorem swap {X Y : Type*} [Fintype X] (K : Finset Y) (f : X → X → Y → Y → ℝ) :
    (∑ x, ∑ y, ∑ v ∈ K, ∑ w ∈ K, f x y v w) =
      ∑ v ∈ K, ∑ w ∈ K, ∑ x, ∑ y, f x y v w := by
  calc
    _ = ∑ x, ∑ v ∈ K, ∑ y, ∑ w ∈ K, f x y v w := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ v ∈ K, ∑ x, ∑ y, ∑ w ∈ K, f x y v w := sum_comm
    _ = ∑ v ∈ K, ∑ x, ∑ w ∈ K, ∑ y, f x y v w :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- All affine maps, including constants. No sampling on the transversal. -/
theorem variance (K V : Finset (ZMod p)) :
    (∑ r : ZMod p, ∑ t : ZMod p, (affCount K V r t - mean K V)^2) =
      (p:ℝ)^2 * mean K V * (1-density V) := by
  let f (r t v : ZMod p) := (if r*v+t ∈ V then (1:ℝ) else 0) - density V
  have h (r t : ZMod p) : affCount K V r t - mean K V = ∑ v ∈ K, f r t v := by
    simp only [f,affCount,mean,sum_sub_distrib,sum_const,nsmul_eq_mul]
  calc
    _ = ∑ r : ZMod p, ∑ t : ZMod p, ∑ v ∈ K, ∑ w ∈ K, f r t v * f r t w := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
      rw [h, sq, sum_mul]
      exact sum_congr rfl fun v _ => mul_sum _ _ _
    _ = ∑ v ∈ K, ∑ w ∈ K, ∑ r : ZMod p, ∑ t : ZMod p, f r t v * f r t w :=
      swap K fun r t v w => f r t v * f r t w
    _ = ∑ _v ∈ K, (p:ℝ)^2 * density V * (1-density V) := by
      refine sum_congr rfl fun v hv => ?_
      rw [sum_eq_single_of_mem v hv (fun w _ hw => off_cov V (Ne.symm hw))]
      exact diag_cov V v
    _ = _ := by rw [sum_const,nsmul_eq_mul,mean]; ring

end LatinStrict
end
