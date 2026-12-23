module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Nut19

theorem odd_cycle_zero {n : ℕ} (hn : Odd n) (f : ZMod n → ℝ)
    (h : ∀ i, f (i - 1) + f (i + 1) = 0) (i : ZMod n) : f i = 0 := by
  have step (j : ZMod n) : f (j + 2) = -f j := by
    have hj := h (j + 1)
    rw [add_sub_cancel_right, show j + 1 + 1 = j + 2 by ring] at hj
    linarith
  have walk (k : ℕ) : f (i + (k : ZMod n) * 2) = (-1 : ℝ) ^ k * f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, show i + ((k : ZMod n) + 1) * 2 = i + k * 2 + 2 by ring,
        step, ih, pow_succ]
      ring
  have closed := walk n
  rw [ZMod.natCast_self, zero_mul, add_zero, hn.neg_one_pow] at closed
  linarith

theorem odd_cycle_constant {n : ℕ} (hn : Odd n) (f : ZMod n → ℝ)
    (h : ∀ i, f (i - 2) + f (i + 2) = 2 * f i) (i : ZMod n) : f i = f 0 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    norm_num at hn
  let : NeZero n := ⟨hn0⟩
  have step (j : ZMod n) :
      f (j + 2 + 2) - f (j + 2) = f (j + 2) - f j := by
    have hj := h (j + 2)
    rw [add_sub_cancel_right] at hj
    linarith
  have walk (j : ZMod n) (k : ℕ) :
      f (j + (k : ZMod n) * 2) = f j + (k : ℝ) * (f (j + 2) - f j) := by
    induction k generalizing j with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, show j + ((k : ZMod n) + 1) * 2 = (j + 2) + k * 2 by ring,
        ih, step, Nat.cast_succ]
      ring
  have period (j : ZMod n) : f (j + 2) = f j := by
    have closed := walk j n
    rw [ZMod.natCast_self, zero_mul, add_zero] at closed
    have hz : (n : ℝ) * (f (j + 2) - f j) = 0 := by linarith
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hnr)
  obtain ⟨m, hm⟩ := hn
  have inv : ((m + 1 : ℕ) : ZMod n) * 2 = 1 := by
    have hz : ((m + m + 1 : ℕ) : ZMod n) = 0 := by
      rw [show m + m + 1 = n by omega, ZMod.natCast_self]
    push_cast at hz ⊢
    calc
      ((m : ZMod n) + 1) * 2 = ((m : ZMod n) + m + 1) + 1 := by ring
      _ = 1 := by rw [hz, zero_add]
  let j := (i * ((m + 1 : ℕ) : ZMod n)).val
  have reach : (j : ZMod n) * 2 = i := by
    dsimp [j]
    rw [ZMod.natCast_zmod_val, mul_assoc, inv, mul_one]
  have target := walk 0 j
  rw [period 0, sub_self, mul_zero, add_zero, zero_add, reach] at target
  exact target

end Nut19

#print axioms Nut19.odd_cycle_zero
#print axioms Nut19.odd_cycle_constant
