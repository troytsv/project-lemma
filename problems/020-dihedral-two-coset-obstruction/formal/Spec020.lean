import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Spec020
open DihedralGroup

def two {p : ℕ} (S : Finset (DihedralGroup (p*p))) (side : Bool) : Prop :=
  let includes (x : ZMod (p*p)) := (if side then sr x else r x) ∈ S
  let residue : ZMod (p*p) →+* ZMod p := ZMod.castHom (dvd_mul_right p p) _
  ∃ i j : ZMod p, i ≠ j ∧ (∃ x, includes x ∧ residue x = i) ∧
    (∃ y, includes y ∧ residue y = j) ∧ ∀ x, includes x → residue x = i ∨ residue x = j

def covers {n : ℕ} (S : Finset (DihedralGroup n)) : Prop :=
  ∀ g, ∃ a ∈ S, ∃ b ∈ S, a * b⁻¹ = g

def exclusion : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ S : Finset (DihedralGroup (p*p)),
  covers S → S.card = 2*p+1 → ∀ side : Bool, ¬ two S side

def five : Prop := ∀ side : Bool, ∃ S : Finset (DihedralGroup 25),
  S.card = 11 ∧ covers S ∧ two (p := 5) S side

end Spec020
