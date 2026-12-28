module

public import Lemma039.Stack
public import Lemma039.LatinLawJoin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset LatinPhase LatinCalibration

namespace LatinOrdered

/-- Divide the unordered-pair estimate by the cube of the number of symbols.
The last correction vanishes for a one-symbol layout. -/
theorem normalize {k n : ℕ} (P : LatinGrid.Layout k n) {J a₀ η M D : ℝ}
    (hn : 0 < n)
    (h : (LatinGrid.raw P : ℝ) ≤ (n : ℝ)^3 * J + (k : ℝ) * n * M^2 / 2 +
      2 * D * Real.sqrt k * (n.choose 2))
    (hj : |J - a₀| < η) :
    (LatinGrid.raw P : ℝ) / (n : ℝ)^3 < a₀ + η + (k : ℝ) * M^2 / (2 * (n : ℝ)^2) +
      D * Real.sqrt k * ((n : ℝ) - 1) / (n : ℝ)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : (n.choose 2 : ℝ) = ((n : ℝ) - 1) * n / 2 := by
    have c := Nat.descFactorial_eq_factorial_mul_choose n 2
    rw [Nat.factorial_two, Nat.descFactorial_succ n 1, Nat.descFactorial_one] at c
    have r := congrArg (fun x : ℕ => (x : ℝ)) c
    simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ n from hn),
      Nat.cast_one, Nat.cast_ofNat] at r
    linarith only [r]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right h (pow_pos hn' 3).le) ?_
  calc
    _ = J + (k : ℝ) * M^2 / (2 * (n : ℝ)^2) +
        D * Real.sqrt k * ((n : ℝ) - 1) / (n : ℝ)^2 := by
      rw [hc]
      field_simp [hn'.ne']
    _ < _ := by linarith only [(abs_lt.mp hj).2]

end LatinOrdered
