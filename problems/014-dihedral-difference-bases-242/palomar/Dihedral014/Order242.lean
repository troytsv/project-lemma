module

public import Dihedral014.Restricted014
public import Dihedral014.NormalizedSearch

@[expose] public section

namespace Dihedral014

theorem no_coset_basis (S : Finset (DihedralGroup 121)) (size : S.card = 23)
    (q : ZMod 11) (hrot : ∀ i : ZMod 121, DihedralGroup.r i ∈ S ↔ red i = q) :
    ¬ DihedralSquare.IsDifferenceBasis S :=
  subgroup_bridge Normalized014.normalized_missing S size q hrot

theorem coset_minimum : IsLeast cosetSizes 24 :=
  coset_minimum_from_failure Normalized014.normalized_missing

end Dihedral014
