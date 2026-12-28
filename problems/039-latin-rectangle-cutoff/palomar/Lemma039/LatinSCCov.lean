module

public import Lemma039.LatinSCDefs

@[expose] public section

open Finset
noncomputable section
namespace LatinStrict

variable {p : ℕ} [Fact p.Prime]

theorem mark_zero (V : Finset (ZMod p)) :
    (∑ x : ZMod p, ((if x ∈ V then (1:ℝ) else 0) - density V)) = 0 := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hv : univ.filter (fun x => x ∈ V) = V := by ext x; simp
  rw [sum_sub_distrib, ← sum_filter, hv, sum_const, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, density, mul_div_cancel₀ _ hp, sub_self]

/-- Two distinct inputs determine the entire affine map, including constant maps. -/
private def evaluatePair {v w : ZMod p} (h : v ≠ w) :
    (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun z := (z.1*v+z.2, z.1*w+z.2)
  invFun z := ((z.1-z.2)/(v-w), z.1-((z.1-z.2)/(v-w))*v)
  left_inv := by
    rintro ⟨r,t⟩
    let z := (r*v+t-(r*w+t))/(v-w)
    have hz : z = r := (div_eq_iff (sub_ne_zero.mpr h)).mpr (by ring)
    change (z, r*v+t-z*v) = (r,t)
    rw [hz, show r*v+t-r*v = t by ring]
  right_inv := by
    rintro ⟨x,y⟩
    let z := (x-y)/(v-w)
    have hz : z*(v-w) = x-y := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    change (z*v+(x-z*v), z*w+(x-z*v)) = (x,y)
    rw [show z*v+(x-z*v) = x by ring, show z*w+(x-z*v) = x-z*(v-w) by ring,
      hz, sub_sub_cancel]

theorem off_cov (V : Finset (ZMod p)) {v w : ZMod p} (h : v ≠ w) :
    (∑ r : ZMod p, ∑ t : ZMod p,
      ((if r*v+t ∈ V then (1:ℝ) else 0) - density V) *
      ((if r*w+t ∈ V then (1:ℝ) else 0) - density V)) = 0 := by
  let f (x : ZMod p) := (if x ∈ V then (1:ℝ) else 0) - density V
  let F (z : ZMod p × ZMod p) := f z.1 * f z.2
  have hf : (∑ x : ZMod p, f x) = 0 := mark_zero V
  calc
    _ = ∑ z : ZMod p × ZMod p, F (evaluatePair h z) :=
      (Fintype.sum_prod_type (fun z => F (evaluatePair h z))).symm
    _ = ∑ z : ZMod p × ZMod p, F z := Equiv.sum_comp (evaluatePair h) F
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_eq_zero fun x _ => ?_
      change (∑ y : ZMod p, f x * f y) = 0
      rw [← mul_sum, hf, mul_zero]

end LatinStrict
end
