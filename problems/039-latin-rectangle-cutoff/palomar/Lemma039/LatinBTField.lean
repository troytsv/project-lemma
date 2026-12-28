module

public import Lemma039.LatinBTPotential
public import Lemma039.LatinBTCompress
public import Lemma039.LatinBTTransform
public import Lemma039.LatinBTVariation

@[expose] public section

open Finset LatinDisc LatinPhase
noncomputable section
namespace LatinBetween

private theorem rms_dc (p : ℕ) [Fact p.Prime] (u v : ℂ)
    (hu : ‖u‖ ≤ 1 / (p:ℝ)) (hv : ‖v‖ ≤ 1 / (p:ℝ)) :
    rms (fun _ : ZMod p => u * v) ≤ 1 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hi : 1/(p:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have ht : ‖u*v‖ ≤ 1/(p:ℝ) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv.trans hi)).trans hu
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  rw [star_const,one_pow]
  calc
    _ ≤ (p:ℝ) * (1/p) := by
      apply mul_le_mul (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)) _ (sq_nonneg _) hp.le
      rw [sq]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ht.trans hi)).trans ht
    _ = _ := by field_simp

/-- Uniform counting bound on all nonzero slopes, for arbitrary real shifts. -/
theorem field_bound (p : ℕ) [Fact p.Prime] (x y : ℝ) :
    (∑ q ∈ LatinPhase.star p, (fieldCorr x y q)^2) ≤ (227:ℝ)^2 := by
  let f (t : ℝ) (s : ZMod p) := (saw (t + arg s) : ℂ)
  have hf (t : ℝ) (s : ZMod p) : ‖f t s‖ ≤ 1 := by
    unfold f
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact saw_bound _
  have he : (fun q : ZMod p => (fieldCorr x y q : ℂ)) =
      fun q => cross (hat (f x)) (hat (f y)) q + hat (f x) 0 * hat (f y) 0 := by
    funext q
    simp only [fieldCorr, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    exact field_expand (f x) (f y) q
  have h : rms (fun q : ZMod p => (fieldCorr x y q : ℂ)) ≤ 227 := by
    rw [he]
    refine (rms_add _ (fun _ : ZMod p => hat (f x) 0 * hat (f y) 0)).trans ?_
    exact (add_le_add
      (cross_budget (f x) (f y) (hf x) (hf y) (saw_tv p x) (saw_tv p y))
      (rms_dc p _ _ (field_zero p x) (field_zero p y))).trans (by norm_num)
  simp only [rms, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact (Real.sqrt_le_iff.mp h).2

end LatinBetween
end
