import ReflectedUse
import ReflectedCompare

/-! Literal checks on the two sides of the minimum-degree hypothesis. -/
namespace Reflected
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1900000

/-- Join two positions on the fifteen-cycle at distances one, two or three. -/
def near (x y : Fin 15) : Bool :=
  let d := x.val - y.val + (y.val - x.val)
  decide (1 ≤ d ∧ (d ≤ 3 ∨ 12 ≤ d))

/-- The neighborhoods of 0 and 7 are disjoint but both meet that of 3.
Four vertices suffice, and even triples with repetitions fail. -/
theorem fifteen :
    (∀ x, near x x = false) ∧
    (∀ x y, near x y = near y x) ∧
    (∀ x, (univ.filter fun y => near x y = true).card = 6) ∧
    (∀ x, near 0 x = true → near 7 x = false) ∧
    (near 0 1 && near 3 1 && near 3 4 && near 7 4) ∧
    (∀ x, near x 0 || near x 3 || near x 7 || near x 10) ∧
    (∀ a b c, ∃ x, near x a = false ∧ near x b = false ∧ near x c = false) ∧
    (∀ s : ℕ, 11466 * s ≤ 3821 * 15 → s ≤ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · have misses : ∀ b c, ∃ x, near x 0 = false ∧ near x b = false ∧ near x c = false := by
      decide
    have shift : ∀ y x, near (x + 1) (y + 1) = near x y := by decide
    have prev : ∀ b : Fin 15, b - 1 + 1 = b := by decide
    intro a
    induction a using Fin.induction with
    | zero => exact misses
    | succ i ih =>
      intro b c
      obtain ⟨x, h, j, k⟩ := ih (b-1) (c-1)
      have step : i.succ = i.castSucc + 1 := (by decide : ∀ j : Fin 14, j.succ = j.castSucc + 1) i
      refine ⟨x+1, ?_, ?_, ?_⟩
      · rw [step, shift, h]
      · simpa only [prev] using (shift (b-1) x).trans j
      · simpa only [prev] using (shift (c-1) x).trans k
  · omega

/-- Dropping the threshold to five would give a false answer on K₆. -/
theorem threshold :
    (∀ x : Fin 6, (univ.erase x).card = 5) ∧
    (∀ S : Finset (Fin 6), (∀ x, ∃ y ∈ S, x ≠ y) → 3821 * 6 < 11466 * S.card) := by
  constructor
  · decide
  · intro S hit
    obtain ⟨x, hx, _⟩ := hit 0
    obtain ⟨y, hy, ne⟩ := hit x
    have few : 1 < S.card := one_lt_card.mpr ⟨x, hx, y, hy, ne⟩
    omega

end Reflected
