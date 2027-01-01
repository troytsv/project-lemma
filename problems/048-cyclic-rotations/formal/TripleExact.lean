import TripleUpper
import TripleAttain

/-! The maximum codimension for binary words of length three times a power of two.
The rotation in the cover sends the basis vector at i to the one at i+j. -/
namespace TriplePeriod
open Module
variable {n : ℕ} [NeZero n]

/-- The n rotated copies of the subspace cover the whole space. -/
def RotatedCover (U : Submodule Bit (Word n)) : Prop :=
  ∀ x : Word n, ∃ j : ℕ, j < n ∧ ∃ u ∈ U, ∀ i : ZMod n, x i = u (i - j)

theorem rotated_iff (U : Submodule Bit (Word n)) : RotatedCover U ↔ Covers U := by
  constructor
  · intro h x
    obtain ⟨j, _, u, hu, eq⟩ := h x
    have same : move j x = u := by
      funext i
      rw [move_at, eq, add_sub_cancel_right]
    exact ⟨j, same.symm ▸ hu⟩
  · intro h x
    obtain ⟨s, hs⟩ := h x
    let j : ZMod n := s
    refine ⟨j.val, ZMod.val_lt j, move s x, hs, ?_⟩
    intro i
    rw [move_at, ZMod.natCast_zmod_val]
    change x i = x (i - j + j)
    rw [sub_add_cancel]

theorem target : Target := by
  intro a
  exact ⟨upper (periodPow a), attained a⟩

/-- Upper bound and attainment, both for the union of the n translates. -/
theorem three_times_power (a : ℕ) :
    (∀ U : Submodule Bit (Word (3 * 2 ^ a)), RotatedCover U →
      3 * 2 ^ a ≤ finrank Bit U + min (2 ^ a) 3) ∧
    (∃ U : Submodule Bit (Word (3 * 2 ^ a)), RotatedCover U ∧
      finrank Bit U + min (2 ^ a) 3 = 3 * 2 ^ a) := by
  obtain ⟨bound, U, h, dim⟩ := target a
  exact ⟨fun V hv => bound V ((rotated_iff V).mp hv), U, (rotated_iff U).mpr h, dim⟩

end TriplePeriod
