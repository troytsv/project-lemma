module

public import Lemma039.Grid
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

/-- The primitive pairs in the literal grid have second Jordan totient cardinality. -/
theorem B_product {m : ℕ} (hm : 0 < m) :
    (B m : ℝ) = (m : ℝ)^2 * ∏ ℓ ∈ m.primeFactors, (1 - 1 / (ℓ : ℝ)^2) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => 1 / (d : ℝ)^2, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · change 1 / ((1 : ℕ) : ℝ)^2 = 1
      simp
    · intro x y _
      change 1 / ((x * y : ℕ) : ℝ)^2 = 1 / (x : ℝ)^2 * (1 / (y : ℝ)^2)
      simp only [Nat.cast_mul, mul_pow, one_div, mul_inv]
  have hprod : ∏ ℓ ∈ m.primeFactors, (1 - 1 / (ℓ : ℝ)^2) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * (1 / (d : ℝ)^2) :=
    ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub f hf hm.ne'
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (B d : ℝ)) (g := fun d => (d : ℝ)^2)).mp
      (fun _ hd => LatinPhase.sum_card hd) m hm
  rw [← hinv, hprod, mul_sum, ← Nat.sum_divisorsAntidiagonal
    (fun d _ => (m : ℝ)^2 * ((ArithmeticFunction.moebius d : ℝ) * (1 / (d : ℝ)^2)))]
  apply sum_congr rfl
  intro x hx
  have hd : (x.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, Nat.cast_mul]
  field_simp

end LatinPhase
end
