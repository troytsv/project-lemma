module

public import Dihedral020.Problem020
public import Dihedral020.Five020

@[expose] public section

namespace Dihedral020Comparator

open DihedralGroup

/-- The residue classes of exponents that occur on the chosen side.
Use false for rotations and true for reflections. -/
def support {p : ℕ} (S : Finset (DihedralGroup (p * p))) (side : Bool) : Set (ZMod p) :=
  {t | ∃ x : ZMod (p * p), (if side then sr x else r x) ∈ S ∧
    ZMod.castHom (dvd_mul_right p p) (ZMod p) x = t}

private theorem two_iff {p : ℕ} (S : Finset (DihedralGroup (p * p))) (side : Bool) :
    Two020.PhysicalTwoCosets S side ↔
      ∃ i j : ZMod p, i ≠ j ∧ support S side = {i, j} := by
  constructor
  · rintro ⟨i, j, hne, hi, hj, hall⟩
    refine ⟨i, j, hne, ?_⟩
    ext t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hall x hx
    · rintro (rfl | rfl)
      · exact hi
      · exact hj
  · rintro ⟨i, j, hne, hs⟩
    refine ⟨i, j, hne, ?_, ?_, ?_⟩
    · change i ∈ support S side
      simp [hs]
    · change j ∈ support S side
      simp [hs]
    · intro x hx
      have h : Two020.q p x ∈ support S side := ⟨x, hx, rfl⟩
      simpa only [hs, Set.mem_insert_iff, Set.mem_singleton_iff] using h

/-- At every prime at least seven, neither side of a difference basis
of size 2p + 1 occupies exactly two residue classes. -/
theorem exclusion (p : ℕ) (prime : p.Prime) (hp : 7 ≤ p)
    (S : Finset (DihedralGroup (p * p)))
    (covers : ∀ g, ∃ a ∈ S, ∃ b ∈ S, a * b⁻¹ = g)
    (size : S.card = 2 * p + 1) (side : Bool) :
    ¬ ∃ i j : ZMod p, i ≠ j ∧ support S side = {i, j} := by
  exact mt (two_iff S side).mpr (Two020.no_two_cosets p prime hp S covers size side)

/-- At five each choice of side occurs in an eleven-element basis. -/
theorem sharp_at_five (side : Bool) :
    ∃ S : Finset (DihedralGroup 25), S.card = 11 ∧
      (∀ g, ∃ a ∈ S, ∃ b ∈ S, a * b⁻¹ = g) ∧
      ∃ i j : ZMod 5, i ≠ j ∧ support (p := 5) S side = {i, j} := by
  obtain ⟨S, size, covers, h⟩ := Two020.exists_two_coset_basis_five side
  exact ⟨S, size, covers, (two_iff (p := 5) S side).mp h⟩

end Dihedral020Comparator
