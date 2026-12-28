module

public import Lemma039.LatinBTBridge
public import Lemma039.LatinGrowthEnergy
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

open Finset LatinBetween LatinGrowth
noncomputable section
namespace LatinEnergy

variable {k N : ℕ}

/-- Both conventions read label to position. Even when labels coincide
    the open interval in the two definitions is the same. -/
theorem occurrences (P : LatinGrid.Layout k N) (u v w : Fin N) :
    strictHits P u v w = (betweenCount P u v w : ℝ) := by
  unfold strictHits between betweenCount
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- A distinct ordered triple contributes the signed coordinate squared.
    Repetitions vanish before summing and both endpoint orders contribute. -/
theorem distinct_eq_twice (P : LatinGrid.Layout k N) :
    distinctSq (strictHits P) k = 2 * energy P := by
  rw [distinctSq, energy_twice, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases huv : u = v
  · simp [huv]
  rw [ite_eq_right huv]
  refine sum_congr rfl fun w _ => ?_
  by_cases hwu : w = u
  · simp [hwu, c3]
  by_cases hwv : w = v
  · simp [hwv, c3]
  simp only [ite_eq_left (show u ≠ v ∧ u ≠ w ∧ v ≠ w from ⟨huv, Ne.symm hwu, Ne.symm hwv⟩),
    c3, ite_eq_right (not_or_intro hwu hwv), occurrences]

/-- The factor two also occurs in the change from N(N−1) to choose(N,2).
    No division by the row count or by the number of triples is needed. -/
theorem rescale (P : LatinGrid.Layout k N) (m p : ℕ)
    (h : (m:ℝ)*p*distinctSq (strictHits P) k ≤
      9*2^40*(k:ℝ)^2*N*(N-1)*(N-2)) :
    (m:ℝ)*p*energy P ≤
      9*(k:ℝ)^2*(N.choose 2:ℝ)*((N:ℝ)-2)*((2:ℝ)^20)^2 := by
  have hc : (N.choose 2 : ℝ) = ((N:ℝ)-1) * N / 2 := by
    by_cases hN : N = 0
    · simp [hN]
    have t := Nat.descFactorial_eq_factorial_mul_choose N 2
    rw [Nat.factorial_two, Nat.descFactorial_succ N 1, Nat.descFactorial_one] at t
    have z := congrArg (fun x : ℕ => (x:ℝ)) t
    simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one, Nat.cast_ofNat] at z
    linarith only [z]
  rw [distinct_eq_twice] at h
  rw [hc]
  linarith only [h]

end LatinEnergy
end
