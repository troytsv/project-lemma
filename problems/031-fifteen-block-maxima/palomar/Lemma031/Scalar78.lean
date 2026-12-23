module

public import Lemma031.Guard78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

structure Quint (δ w x : ℝ) (n : ℕ) : Prop where
  lower : 14-4*δ ≤ w
  nn : 0 ≤ x
  upper : 3*x ≤ (n:ℝ)*(51-w-δ)

structure Isolated (a b c d e F : ℝ) (n : ℕ) : Prop where
  ce : n ≤ 1 → SkipCE (fun t => t = 78) a b c d e
  de : n ≤ 1 → SkipDE (fun t => t = 78) a b c d e
  both : n ≤ 1 → OffTwo (fun t => t = 78 ∨ t+F = 78) a b c d e

structure Ends (a b c d e F : ℝ) : Prop where
  left : LeftPath (fun t => t ≤ 78 ∧ 78 ≤ t+F) a b c d e
  right : RightPath (fun t => t ≤ 78 ∧ 78 ≤ t+F) a b c d e

set_option maxHeartbeats 550000 in
/-- The whole distribution of at most two contacts. No symmetry
quotient on these sites or choices of the contacting fours. -/
theorem chooseTwo {i j k l m : ℕ} (bound : i+j+k+l+m ≤ 2) :
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ m = 0 ∨
    i = 2 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ m = 0 ∨
    i = 1 ∧ j = 1 ∧ k = 0 ∧ l = 0 ∧ m = 0 ∨
    i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 ∧ m = 0 ∨
    i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 ∧ m = 0 ∨
    i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∨
    i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ m = 0 ∨
    i = 0 ∧ j = 2 ∧ k = 0 ∧ l = 0 ∧ m = 0 ∨
    i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 ∧ m = 0 ∨
    i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 ∧ m = 0 ∨
    i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∨
    i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 0 ∧ m = 0 ∨
    i = 0 ∧ j = 0 ∧ k = 2 ∧ l = 0 ∧ m = 0 ∨
    i = 0 ∧ j = 0 ∧ k = 1 ∧ l = 1 ∧ m = 0 ∨
    i = 0 ∧ j = 0 ∧ k = 1 ∧ l = 0 ∧ m = 1 ∨
    i = 0 ∧ j = 0 ∧ k = 1 ∧ l = 0 ∧ m = 0 ∨
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 2 ∧ m = 0 ∨
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 1 ∧ m = 1 ∨
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 1 ∧ m = 0 ∨
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ m = 2 ∨
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 := by
  have lt : ∀ x : ℕ, x ≤ 2 → x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases lt i (by omega) with rfl|rfl|rfl <;>
    rcases lt j (by omega) with rfl|rfl|rfl <;> try (exfalso; omega)
  all_goals rcases lt k (by omega) with rfl|rfl|rfl <;> try (exfalso; omega)
  all_goals rcases lt l (by omega) with rfl|rfl|rfl <;> try (exfalso; omega)
  all_goals rcases lt m (by omega) with rfl|rfl|rfl <;> norm_num at *

end Stars15.Frame78
