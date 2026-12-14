module

public import Bala021.Pilot
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace BalaPilot
open Finset
variable {R : Type*} [CommRing R]

def weight (b c : R) (k : ℕ) : R := c^k * b^(k.choose 2)

def row (b c : R) (n : ℕ) : R :=
  ∑ k ∈ range n, weight b c k * ∏ j ∈ Ico (k+1) n, (b^j-1)

theorem step (b c : R) (n : ℕ) :
    row b c (n+1) = (b^n-1)*row b c n + weight b c n := by
  unfold row
  rw [sum_range_succ, Ico_self, prod_empty, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_range.mp hk))]
  ring

theorem wstep (b c : R) (n : ℕ) :
    weight b c (n+1) = c*b^n*weight b c n := by
  unfold weight
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, pow_add, pow_succ]
  ring

theorem wshift (b c : R) (n e : ℕ) :
    weight b c (n+e) = weight b c n * weight b c e * (b^e)^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [Nat.succ_add, wstep, ih, pow_add, wstep, pow_succ (b^e)]
    ring

theorem five [IsLocalRing R] {b c : R} (hb : IsUnit b) (hc : IsUnit c) (e : ℕ)
    (out : ∀ n : ℕ, 1 ≤ n → n ≤ 5 → row b c (n+e) = row b c n) :
    (b^e = 1 ∧ weight b c e = 1) ∨
    (b^e = -1 ∧ b = -1 ∧ c^2 - 2*c + 2 = 0 ∧ c*(1+weight b c e) = 2) := by
  have hw (k : ℕ) : IsUnit (weight b c k) := (hc.pow k).mul (hb.pow _)
  have compare (n : ℕ) (h : 1 ≤ n) (l : n ≤ 4) :
      (b^e-1)*b^n*row b c n = weight b c n * (1-weight b c e*(b^e)^n) := by
    have hn := out (n+1) (by omega) (by omega)
    rw [Nat.succ_add, step, step, out n h (by omega), pow_add, wshift] at hn
    linear_combination hn
  have first : residual b c (b^e) (weight b c e) 0 = 0 := by
    have h := compare 1 (by decide) (by decide)
    have r : row b c 1 = 1 := by simp [row, weight]
    have w : weight b c 1 = c := by simp [weight]
    rw [r,w] at h
    unfold residual
    linear_combination -h
  have next (n : ℕ) (h : 1 ≤ n) (l : n ≤ 3) :
      residual b c (b^e) (weight b c e) n = 0 := by
    have i := compare n h (by omega)
    have j := compare (n+1) (by omega) (by omega)
    rw [step, wstep, pow_succ b n] at j
    apply (hw n).mul_right_eq_zero.mp
    unfold residual
    linear_combination b*(b^n-1)*i - j
  exact elimination hb hc (hb.pow e) (hw e) first
    (next 1 (by decide) (by decide)) (next 2 (by decide) (by decide))
    (next 3 (by decide) (by decide))

end BalaPilot
