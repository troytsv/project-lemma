module

public import Lemma040.HSDefs
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Heavy16
open Finset
set_option autoImplicit false

theorem arithmetic (n : Nat) (u h p : ℝ) (total : u+h=123) (pos : 0 ≤ p)
    (load : 4*u+5*h+p ≤ 576) (count : 4*h ≤ 57*(16-(n:ℝ))+p)
    (cap : u ≤ (n:ℝ)*7) (size : n ≤ 16) :
    39+p ≤ u ∧ 57*(n:ℝ)-381 ≤ 5*u ∧ 5*h ≤ (L n : ℝ) ∧ 6 ≤ n := by
  have inc : 39+p ≤ u := by linarith only [total, load]
  have high : 57*(n:ℝ)-381 ≤ 5*u := by linarith only [total, count, inc]
  refine ⟨inc, high, ?_, ?_⟩
  · by_cases small : n ≤ 10
    · have flat : (L n : ℝ) = 420 := by
        exact_mod_cast (show L n = 420 from min_eq_left (by omega : 420 ≤ 996-57*n))
      linarith only [total, inc, pos, flat]
    · have slope : (L n : ℝ) + 57*(n:ℝ) = 996 := by
        exact_mod_cast (show L n + 57*n = 996 by
          rw [L, min_eq_right (show 996-57*n ≤ 420 by omega)]
          omega)
      linarith only [total, high, slope]
  · by_contra hn
    have low : (n:ℝ) ≤ 5 := by exact_mod_cast (show n ≤ 5 by omega)
    linarith only [inc, pos, cap, low]

theorem uniform_bound (n : Nat) (x z : ℝ) (h : 6 ≤ n) (pos : 0 < x)
    (cap : x ≤ 7)
    (exact_bound : max 39 ((57*(n:ℝ)-381)/5) ≤ z+((n-6:Nat):ℝ)*x) :
    39 ≤ z+4*x := by
  obtain ⟨flat, slope⟩ := max_le_iff.mp exact_bound
  by_cases small : n ≤ 10
  · have len : ((n-6:Nat):ℝ) ≤ 4 := by exact_mod_cast (show n-6 ≤ 4 by omega)
    exact flat.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right len pos.le))
  · have large : 11 ≤ (n:ℝ) := by exact_mod_cast (show 11 ≤ n by omega)
    have tail : ((n-6:Nat):ℝ)+6 = (n:ℝ) := by exact_mod_cast Nat.sub_add_cancel h
    have cost := mul_le_mul_of_nonneg_left cap (show 0 ≤ (n:ℝ)-10 by linarith only [large])
    rw [show ((n-6:Nat):ℝ) = (n:ℝ)-6 by linarith only [tail], sub_mul] at slope
    rw [sub_mul] at cost
    linarith only [large, cost, slope]

end Heavy16
