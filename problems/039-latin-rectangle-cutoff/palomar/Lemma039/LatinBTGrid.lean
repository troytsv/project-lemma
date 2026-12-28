module

public import Lemma039.LatinBTCore

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

theorem saw_bound (x : ℝ) : |saw x| ≤ 1 := by
  unfold saw
  split
  · norm_num
  · exact abs_le.mpr ⟨by linarith [Int.fract_lt_one x], by linarith [Int.fract_nonneg x]⟩

private theorem saw_unit {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    saw y = 1 - 2*y - (if y = 0 then 1 else 0) := by
  rw [saw, Int.fract_eq_self.mpr ⟨hy,hy'⟩]
  by_cases h : y = 0 <;> simp [h]

/-- The centered jump is counted once, even when the whole grid has one point. -/
theorem saw_grid {a : ℕ} (ha : 0 < a) (x : ℝ) :
    (∑ j ∈ range a, saw (x + (j : ℝ) / a)) = saw (a*x) := by
  have hp : 0 < (a : ℝ) := by exact_mod_cast ha
  let G (y : ℝ) := ∑ j ∈ range a, saw ((y + j) / a)
  have step (y : ℝ) : G (y + 1) = G y := by
    let g (j : ℕ) := saw ((y + j) / a)
    have wrap : g a = g 0 := by
      dsimp only [g]
      rw [Nat.cast_zero, add_zero, add_div, div_self hp.ne']
      exact saw_period ⟨1, by rw [Int.cast_one]⟩
    calc
      G (y + 1) = ∑ j ∈ range a, g (j + 1) := by
        apply sum_congr rfl
        intro j _
        dsimp only [g]
        rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℝ)]
      _ = ∑ j ∈ range a, g j := by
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
  have unit (y : ℝ) (hy : 0 ≤ y) (hy' : y < 1) : G y = saw y := by
    let Q (z : ℝ) := z - z*(z-1)/a
    let g (j : ℕ) := Q (y + j) + (if j = 0 then (if y = 0 then 1 else 0) else 0)
    calc
      G y = ∑ j ∈ range a, (g (j + 1) - g j) := by
        apply sum_congr rfl
        intro j hj
        have hj' : (j : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
        have z0 : 0 ≤ (y + j) / a := div_nonneg (add_nonneg hy (Nat.cast_nonneg _)) hp.le
        have z1 : (y + j) / a < (1 : ℝ) := by
          apply (div_lt_iff₀ hp).mpr
          linarith
        have jump : (if (y + j) / a = 0 then (1 : ℝ) else 0) =
            (if j = 0 then (if y = 0 then 1 else 0) else 0) := by
          by_cases hj0 : j = 0
          · subst j
            rw [Nat.cast_zero, add_zero, ite_eq_left (rfl : (0 : ℕ) = 0)]
            by_cases h : y = 0
            · rw [h, zero_div]
            · rw [ite_eq_right (div_ne_zero h hp.ne'), ite_eq_right h]
          · have jp : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
            have zp := div_pos (add_pos_of_nonneg_of_pos hy jp) hp
            rw [ite_eq_right zp.ne', ite_eq_right hj0]
        rw [saw_unit z0 z1, jump]
        dsimp only [g, Q]
        have hnext : j + 1 ≠ 0 := Nat.succ_ne_zero _
        rw [ite_eq_right hnext, Nat.cast_add, Nat.cast_one]
        ring
      _ = g a - g 0 := sum_range_sub g a
      _ = saw y := by
        have hzero : g 0 = Q y + (if y = 0 then 1 else 0) := by simp [g]
        have hend : g a = Q (y + a) := by simp [g, ha.ne']
        rw [saw_unit hy hy', hzero, hend]
        dsimp only [Q]
        field_simp
        ring
  calc
    _ = G (a * x) := by
      apply sum_congr rfl
      intro j _
      rw [add_div, mul_div_cancel_left₀ _ hp.ne']
    _ = G (Int.fract (a * x)) := reduce _
    _ = saw (Int.fract (a * x)) := unit _ (Int.fract_nonneg _) (Int.fract_lt_one _)
    _ = saw (a * x) := by
      unfold saw
      rw [Int.fract_eq_self.mpr ⟨Int.fract_nonneg (a * x), Int.fract_lt_one _⟩]

theorem saw_mod (p : ℕ) [NeZero p] (x : ℝ) :
    (∑ s : ZMod p, saw (x + LatinPhase.arg s)) = saw (p*x) := by
  rw [← saw_grid (NeZero.pos p) x]
  apply sum_bij' (fun (s : ZMod p) _ => s.val) (fun (j : ℕ) _ => (j : ZMod p))
  · exact fun s _ => mem_range.mpr (ZMod.val_lt s)
  · exact fun _ _ => mem_univ _
  · exact fun s _ => ZMod.natCast_zmod_val s
  · exact fun j hj => (ZMod.val_natCast p j).trans (Nat.mod_eq_of_lt (mem_range.mp hj))
  · exact fun _ _ => rfl

end LatinBetween
end
