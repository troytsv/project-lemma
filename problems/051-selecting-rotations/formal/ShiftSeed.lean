import ShiftGuarantee

/-! A short subspace and its selected rotations. -/
namespace TriplePeriod.RotationCount.Stride

variable {m n : ℕ}

/-- One selected shift and one source word must work at every position. -/
def Selected (U : Submodule Bit (Word n)) (S : Finset (Fin n)) : Prop :=
  ∀ x : Word n, ∃ s ∈ S, ∃ u ∈ U, ∀ j : ZMod n, x j = u (j - (s.val : ZMod n))

/-- The second condition concerns one short word, with no specified origin. -/
def Essential (V : Submodule Bit (Word m)) : Prop :=
  Covers V ∧ ∃ w : Word m, ∃ k : Fin m, ∀ t : Fin m, move t.val w ∈ V ↔ t = k

end TriplePeriod.RotationCount.Stride
