module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

namespace CosetSpec014

def minimum : Prop := IsLeast {k : ℕ | ∃ S : Finset (DihedralGroup 121),
  S.card = k ∧ (∀ g : DihedralGroup 121, ∃ a ∈ S, ∃ b ∈ S, a*b⁻¹=g) ∧
    ∃ q : ZMod 11, ∀ i : ZMod 121, DihedralGroup.r i ∈ S ↔
      ZMod.castHom (by decide : 11 ∣ 121) (ZMod 11) i = q} 24

end CosetSpec014
