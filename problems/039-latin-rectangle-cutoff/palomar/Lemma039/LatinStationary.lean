module

public import Mathlib.Algebra.BigOperators.Field
public import Lemma039.Mixture
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

open Finset LatinPhase
noncomputable section

namespace LatinCalibration

variable {I : Type*} [Fintype I]

section OrderedField
variable {K : Type*} [Field K]

def liftRow (P : I → I → K) : (I → K) →ₗ[K] (I → K) where
  toFun x j := ∑ i, x i * P i j
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r x := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem preserve (P : I → I → K) (total : ∀ i, ∑ j, P i j = 1) (x : I → K) :
    ∑ j, liftRow P x j = ∑ i, x i := by
  change ∑ j, ∑ i, x i * P i j = _
  rw [sum_comm]
  simp only [← mul_sum, total, mul_one]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Any mass-preserving matrix over an ordered field has a nonzero fixed vector. -/
theorem signed_fixed [Nonempty I] (P : I → I → K) (total : ∀ i, ∑ j, P i j = 1) :
    ∃ x : I → K, liftRow P x = x ∧ x ≠ 0 := by
  let T : (I → K) →ₗ[K] (I → K) := liftRow P - LinearMap.id
  have ns : ¬ Function.Surjective T := by
    intro h
    obtain ⟨x, hx⟩ := h (fun _ => 1)
    have e : ∑ i, T x i = 0 := by
      change ∑ i, (liftRow P x i - x i) = 0
      rw [sum_sub_distrib, preserve P total, sub_self]
    rw [hx, sum_const, card_univ, nsmul_eq_mul, mul_one] at e
    exact (Nat.cast_pos.mpr (Fintype.card_pos (α := I)) : (0:K) < Fintype.card I).ne' e
  have ni : ¬ Function.Injective T := fun hi => ns (LinearMap.surjective_of_injective hi)
  unfold Function.Injective at ni
  push Not at ni
  obtain ⟨x, y, eq, ne⟩ := ni
  refine ⟨x - y, ?_, sub_ne_zero.mpr ne⟩
  apply sub_eq_zero.mp
  change T (x - y) = 0
  rw [map_sub, eq, sub_self]

/-- Taking absolute values loses no mass because the transition has nonnegative entries. -/
theorem invariant_weights [Nonempty I] (P : I → I → K) (pos : ∀ i j, 0 ≤ P i j)
    (total : ∀ i, ∑ j, P i j = 1) :
    ∃ w : I → K, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ j, ∑ i, w i * P i j = w j := by
  obtain ⟨x, eq, nz⟩ := signed_fixed P total
  let v (i : I) := |x i|
  have dom (j : I) : v j ≤ liftRow P v j := by
    change |x j| ≤ ∑ i, |x i| * P i j
    conv_lhs => rw [← eq]
    change |∑ i, x i * P i j| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun i _ => (by rw [abs_mul, abs_of_nonneg (pos i j)])
  have fixed (j : I) : liftRow P v j = v j := by
    by_contra h
    exact (preserve P total v).symm.not_lt
      (sum_lt_sum (fun i _ => dom i) ⟨j, mem_univ j, lt_of_le_of_ne (dom j) (Ne.symm h)⟩)
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨i, hi⟩ := hn
  have hp : 0 < ∑ j, v j :=
    sum_pos' (fun j _ => abs_nonneg _) ⟨i, mem_univ i, abs_pos.mpr hi⟩
  refine ⟨fun i => v i / ∑ j, v j, fun _ => div_nonneg (abs_nonneg _) hp.le,
    by simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hp.ne'], fun j => ?_⟩
  change ∑ i, (v i / (∑ k, v k)) * P i j = v j / (∑ k, v k)
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact congrArg (fun z => z / ∑ k, v k) (fixed j)

end OrderedField

/-- Test-function form of stationarity. The transition is used only to construct weights. -/
theorem stationary_test (P : I → I → ℝ) (μ : Law I)
    (stat : ∀ j, ∑ i, μ.w i * P i j = μ.w j) (f : I → ℝ) :
    ∑ i, μ.w i * (∑ j, P i j * f j) = ∑ j, μ.w j * f j := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, stat]

end LatinCalibration
end
