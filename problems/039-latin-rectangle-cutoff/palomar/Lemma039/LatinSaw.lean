module

public import Lemma039.Distribution

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

private theorem saw_step (z : ℝ) : Int.fract (z + 1) = Int.fract z := by
  simpa only [Int.cast_one] using Int.fract_add_intCast z (1 : ℤ)

/-- The shifted grid sum of fractional parts, including shifts at a jump. -/
theorem fract_grid {h : ℕ} (hh : 0 < h) (x : ℝ) :
    (∑ j ∈ range h, Int.fract (x + (j : ℝ) / h)) =
      Int.fract (h * x) + ((h : ℝ) - 1) / 2 := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  let G (y : ℝ) := ∑ j ∈ range h, Int.fract ((y + j) / h)
  have step (y : ℝ) : G (y + 1) = G y := by
    let g (j : ℕ) := Int.fract ((y + j) / h)
    have wrap : g h = g 0 := by
      dsimp only [g]
      rw [Nat.cast_zero, add_zero, add_div, div_self hp.ne', saw_step]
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
  have unit (y : ℝ) (hy : 0 ≤ y) (hy' : y < 1) :
      G y = y + ((h : ℝ) - 1) / 2 := by
    let Q (z : ℝ) := z * (z - 1) / (2 * (h : ℝ))
    let g (j : ℕ) := Q (y + j)
    calc
      G y = ∑ j ∈ range h, (g (j + 1) - g j) := by
        apply sum_congr rfl
        intro j hj
        have hj' : (j : ℝ) + 1 ≤ h := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
        have z0 : 0 ≤ (y + j) / h := div_nonneg (add_nonneg hy (Nat.cast_nonneg _)) hp.le
        have z1 : (y + j) / h < (1 : ℝ) := by
          apply (div_lt_iff₀ hp).mpr
          linarith
        rw [Int.fract_eq_self.mpr ⟨z0, z1⟩]
        dsimp only [g, Q]
        rw [Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      _ = g h - g 0 := sum_range_sub g h
      _ = y + ((h : ℝ) - 1) / 2 := by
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
    _ = Int.fract (h * x) + ((h : ℝ) - 1) / 2 :=
      unit _ (Int.fract_nonneg _) (Int.fract_lt_one _)

private theorem saw_indicator (y t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (if Int.fract y < t then (1 : ℝ) else 0) = t + Int.fract (y - t) - Int.fract y := by
  have shift : y - t = Int.fract y - t + (⌊y⌋ : ℝ) := by
    linarith only [Int.fract_add_floor y]
  rw [shift, Int.fract_add_intCast]
  by_cases h : Int.fract y < t
  · have lo : 0 ≤ Int.fract y - t + 1 := by linarith only [Int.fract_nonneg y, ht']
    have hi : Int.fract y - t + 1 < 1 := by linarith only [h]
    rw [ite_eq_left h, ← saw_step (Int.fract y - t), Int.fract_eq_self.mpr ⟨lo, hi⟩]
    ring
  · have lo : 0 ≤ Int.fract y - t := sub_nonneg.mpr (le_of_not_gt h)
    have hi : Int.fract y - t < 1 := by linarith only [Int.fract_lt_one y, ht]
    rw [ite_eq_right h, Int.fract_eq_self.mpr ⟨lo, hi⟩]
    ring

/-- Unnormalized discrepancy of the half-open interval [0,t) on a full grid. -/
theorem half_open {h : ℕ} (hh : 0 < h) (x t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |(∑ j ∈ range h, if Int.fract (x + (j : ℝ) / h) < t then (1 : ℝ) else 0) -
      (h : ℝ) * t| ≤ 1 := by
  have hs : (∑ j ∈ range h, if Int.fract (x + (j : ℝ) / h) < t then (1 : ℝ) else 0) =
      ∑ j ∈ range h, (t + Int.fract (x - t + (j : ℝ) / h) - Int.fract (x + (j : ℝ) / h)) := by
    apply sum_congr rfl
    intro j _
    rw [saw_indicator _ _ ht ht', show x + (j : ℝ) / h - t = x - t + (j : ℝ) / h by ring]
  rw [hs, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      fract_grid hh (x - t), fract_grid hh x]
  apply abs_le.mpr
  constructor <;> linarith only [Int.fract_nonneg (h * x), Int.fract_lt_one (h * x),
    Int.fract_nonneg (h * (x - t)), Int.fract_lt_one (h * (x - t))]

end LatinCalibration
end
