module

public import Lemma039.CorePhase

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

/-- Multiplication for the periodic second Bernoulli polynomial, with arbitrary shift. -/
theorem beta_grid {h : ℕ} (hh : 0 < h) (x : ℝ) :
    (∑ j ∈ range h, beta (x + (j : ℝ) / h)) = beta (h * x) / h := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  let G (y : ℝ) := ∑ j ∈ range h, beta ((y + j) / h)
  -- Advancing one grid point replaces only the first term by its period translate.
  have step (y : ℝ) : G (y + 1) = G y := by
    let g (j : ℕ) := beta ((y + j) / h)
    have wrap : g h = g 0 := by
      dsimp only [g]
      rw [Nat.cast_zero, add_zero, add_div, div_self hp.ne']
      simpa only [Nat.cast_one] using beta_add_nat (y / h) 1
    calc
      G (y + 1) = ∑ j ∈ range h, g (j + 1) := by
        apply sum_congr rfl
        intro j _
        dsimp only [g]
        rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℝ)]
      _ = ∑ j ∈ range h, g j := by
        rw [← sub_eq_zero, ← sum_sub_distrib, sum_range_sub g, wrap, sub_self]
      _ = G y := rfl
  have shifts (y : ℝ) (d : ℤ) : G (y + d) = G y := by
    induction d using Int.induction_on with
    | zero => rw [Int.cast_zero, add_zero]
    | succ i ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, step, ih]
    | pred i ih =>
      rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]
      apply Eq.trans (step _).symm
      rw [sub_add_cancel, ih]
  have reduce (y : ℝ) : G y = G (Int.fract y) := by
    simpa only [Int.fract_add_floor] using shifts (Int.fract y) ⌊y⌋
  -- On one period the cubic Q has forward difference beta (z / h).
  have unit (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : G y = beta y / h := by
    let Q (z : ℝ) :=
      (z * (z - 1) * (2*z - 1) - 3*(h : ℝ)*z*(z - 1) + (h : ℝ)^2*z) / (6*(h : ℝ)^2)
    let g (j : ℕ) := Q (y + j)
    calc
      G y = ∑ j ∈ range h, (g (j + 1) - g j) := by
        apply sum_congr rfl
        intro j hj
        have hj' : (j : ℝ) + 1 ≤ h := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
        have z0 : 0 ≤ (y + j) / h := div_nonneg (add_nonneg hy (Nat.cast_nonneg _)) hp.le
        have z1 : (y + j) / h ≤ (1 : ℝ) := by
          apply (div_le_iff₀ hp).mpr
          linarith
        rw [beta_unit z0 z1]
        dsimp only [g, Q]
        rw [Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      _ = g h - g 0 := sum_range_sub g h
      _ = beta y / h := by
        rw [beta_unit hy hy']
        dsimp only [g, Q]
        rw [Nat.cast_zero]
        field_simp
        ring
  calc
    _ = G (h * x) := by
      apply sum_congr rfl
      intro j _
      rw [add_div, mul_div_cancel_left₀ _ hp.ne']
    _ = G (Int.fract (h * x)) := reduce _
    _ = beta (Int.fract (h * x)) / h :=
      unit _ (Int.fract_nonneg _) (Int.fract_lt_one _).le
    _ = beta (h * x) / h := by
      unfold beta
      rw [Int.fract_eq_self.mpr ⟨Int.fract_nonneg (h * x), Int.fract_lt_one _⟩]

end LatinPhase
end
