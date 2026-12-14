module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

namespace Dihedral020Comparator

open DihedralGroup

/-- The residue classes of exponents that occur on the chosen side.
Use false for rotations and true for reflections. -/
def support {p : ℕ} (S : Finset (DihedralGroup (p * p))) (side : Bool) : Set (ZMod p) :=
  {t | ∃ x : ZMod (p * p), (if side then sr x else r x) ∈ S ∧
    ZMod.castHom (dvd_mul_right p p) (ZMod p) x = t}

/-- At every prime at least seven, neither side of a difference basis
of size 2p + 1 occupies exactly two residue classes. -/
theorem exclusion (p : ℕ) (prime : p.Prime) (hp : 7 ≤ p)
    (S : Finset (DihedralGroup (p * p)))
    (covers : ∀ g, ∃ a ∈ S, ∃ b ∈ S, a * b⁻¹ = g)
    (size : S.card = 2 * p + 1) (side : Bool) :
    ¬ ∃ i j : ZMod p, i ≠ j ∧ support S side = {i, j} := by
  sorry

/-- At five each choice of side occurs in an eleven-element basis. -/
theorem sharp_at_five (side : Bool) :
    ∃ S : Finset (DihedralGroup 25), S.card = 11 ∧
      (∀ g, ∃ a ∈ S, ∃ b ∈ S, a * b⁻¹ = g) ∧
      ∃ i j : ZMod 5, i ≠ j ∧ support (p := 5) S side = {i, j} := by
  sorry

end Dihedral020Comparator
