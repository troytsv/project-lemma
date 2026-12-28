module

public import Lemma039.LatinBTSpectrum
public import Lemma039.LatinBTGrid

@[expose] public section

open Finset LatinDisc
noncomputable section
namespace LatinBetween

/-- Centering the jump leaves a grid mean of magnitude at most one grid step. -/
theorem field_zero (p : ℕ) [Fact p.Prime] (x : ℝ) :
    ‖hat (fun s : ZMod p => (saw (x + LatinPhase.arg s) : ℂ)) 0‖ ≤ 1 / (p : ℝ) := by
  simp only [hat, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one,
    ← Complex.ofReal_sum, saw_mod]
  rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  exact div_le_div_of_nonneg_right (saw_bound _) (Nat.cast_nonneg _)

variable {p : ℕ} [Fact p.Prime]

/-- A complete line average, including slope zero. The two factors are not conjugated. -/
theorem field_expand (f g : ZMod p → ℂ) (q : ZMod p) :
    (∑ s : ZMod p, f s * g (q*s)) / (p : ℂ) =
      cross (hat f) (hat g) q + hat f 0 * hat g 0 := by
  have hexpand (s : ZMod p) :
      f s * g (q*s) = ∑ h : ZMod p, f s * chi p (-((-q*h)*s)) * hat g h := by
    rw [← inversion g (q*s), mul_sum]
    apply sum_congr rfl
    intro h _
    rw [show -((-q*h)*s) = h*(q*s) by ring]
    ring
  calc
    _ = ∑ h : ZMod p, hat f (-q*h) * hat g h := by
      simp only [hexpand]
      rw [sum_comm, sum_div]
      apply sum_congr rfl
      intro h _
      rw [← sum_mul]
      unfold hat
      rw [div_mul_eq_mul_div]
    _ = _ := by rw [cross, LatinPhase.sum_star, mul_zero, sub_add_cancel]

end LatinBetween
end
