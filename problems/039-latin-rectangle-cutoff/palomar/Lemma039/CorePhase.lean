module

public import Lemma039.Classes
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

def beta (t : ℝ) : ℝ := (Int.fract t)^2 - Int.fract t + 1/6
def folded (t : ℝ) : ℝ := 2 * min (Int.fract t) (1 - Int.fract t)
def ell (z : ℝ) : ℝ := z^2 - z + 1/2

theorem beta_zero : beta 0 = 1/6 := by simp [beta]

theorem beta_add_int (x : ℝ) (z : ℤ) : beta (x+z) = beta x := by
  simp [beta]

theorem beta_add_nat (x : ℝ) (z : ℕ) : beta (x+z) = beta x := by
  simpa using beta_add_int x z

theorem folded_add_int (x : ℝ) (z : ℤ) : folded (x+z) = folded x := by
  simp [folded]

theorem beta_unit {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    beta x = x^2 - x + 1/6 := by
  rcases h.eq_or_lt with rfl|ht
  · norm_num [beta]
  · unfold beta
    rw [Int.fract_eq_self.mpr ⟨hx,ht⟩]

end LatinPhase
end
