import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Order.Bounds.Defs

/-! Integer statement of the position problem in Li, Ling, Sun and Zhu,
arXiv:2610.19965v1, (1.2) and Question 3.1. -/

namespace PrimePowerSum

/-- Every position has some coordinate nonzero modulo n. The chosen set
of positions is nonempty and has no prescribed cardinality. -/
def Forces (r n N : ℕ) : Prop :=
  ∀ a : Fin N → Fin r → ℤ,
    (∀ i, ∃ j, ¬ ((n : ℤ) ∣ a i j)) →
    ∃ s : Finset (Fin N), s.Nonempty ∧
      (∀ j, (n : ℤ) ∣ ∑ i ∈ s, a i j) ∧
      (∃ j, ¬ ((n : ℤ) ^ 2 ∣ ∑ i ∈ s, a i j))

end PrimePowerSum
