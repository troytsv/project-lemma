module

public import Lemma039.LatinGrowthEnergy
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
noncomputable section
namespace LatinGrowth

variable {k N : ℕ}

def moment (P : LatinGrid.Layout k N) :=
  orderedDeviation P / ((N:ℝ) * ((N:ℝ)-1) * ((N:ℝ)-2))

/-- Only a change of normalization, with no assumption about the distribution
    of the positions or the size of the centered moment. -/
theorem energy_moment (P : LatinGrid.Layout k N) (hk : 0 < k) (hn : 3 ≤ N) :
    energy P = 9*(k:ℝ)^2*(N.choose 2:ℝ)*((N:ℝ)-2)*moment P := by
  have hp : (3:ℝ) ≤ N := by exact_mod_cast hn
  have b : (0:ℝ) < (N:ℝ)-1 := by linarith only [hp]
  have c : (0:ℝ) < (N:ℝ)-2 := by linarith only [hp]
  have d : (0:ℝ) < N := by linarith only [hp]
  have hc : (N.choose 2 : ℝ) = ((N:ℝ)-1) * N / 2 := by
    have t := Nat.descFactorial_eq_factorial_mul_choose N 2
    rw [Nat.factorial_two, Nat.descFactorial_succ N 1, Nat.descFactorial_one] at t
    have z := congrArg (fun x : ℕ => (x:ℝ)) t
    simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one, Nat.cast_ofNat] at z
    linarith only [z]
  rw [hc,moment]
  field_simp
  linarith only [energy_ordered P hk]

theorem energy_budget (P : LatinGrid.Layout k N) (hk : 0 < k) (hn : 3 ≤ N)
    {m p : ℕ} {b : ℝ} (h : (m:ℝ)*p*moment P ≤ b) :
    (m:ℝ)*p*energy P ≤ 9*(k:ℝ)^2*(N.choose 2:ℝ)*((N:ℝ)-2)*b := by
  have b0 : (0:ℝ) ≤ (N:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ N by omega))
  rw [energy_moment P hk hn,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end LatinGrowth
end
