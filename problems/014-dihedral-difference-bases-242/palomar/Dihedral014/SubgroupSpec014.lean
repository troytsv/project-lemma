module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

namespace Spec014

def normalizedFailure : Prop :=
  ∀ d : Fin 9 → Fin 11, ∃ t : Fin 121, t.val % 11 ≠ 0 ∧
    let L : List Nat := [0,11,1] ++ (List.finRange 9).map (fun i => i.val+2+11*(d i).val)
    ∀ a ∈ L, ∀ b ∈ L, (a+121-b)%121 ≠ t.val

def subgroupConclusion : Prop :=
  ∀ S : Finset (DihedralGroup 121), S.card = 23 → ∀ q : ZMod 11,
    (∀ i : ZMod 121, DihedralGroup.r i ∈ S ↔
      ZMod.castHom (by decide : 11 ∣ 121) (ZMod 11) i = q) →
    ¬ (∀ g : DihedralGroup 121, ∃ a ∈ S, ∃ b ∈ S, a*b⁻¹ = g)

def subgroupBridge := normalizedFailure → subgroupConclusion

end Spec014
