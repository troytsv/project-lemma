module

public import Lemma040.EPShape

@[expose] public section

namespace Capacity16.Pencil8
set_option autoImplicit false

theorem totals {k v r u n : Nat} (large : 41*k ≤ 12*v) (own : r ≤ 3)
    (primary : (126-30*r)*v + (if r = 3 then 2*n else 0) ≤ (420-102*r)*k + 6*u)
    (missing : (8*v+3*u+n ≤ 32*k ∧ u ≤ 8*((4*k-v)/3)+n) ∨
      (u ≤ 9*((4*k-v)/3) ∧ (r = 3 → 15*v ≤ 45*k+4*(9*((4*k-v)/3))))) :
    5*v ≤ 15*k + 12*((4*k-v)/3) := by
  generalize ((4*k-v)/3) = a at missing ⊢
  by_cases last : r = 3
  · subst r
    change 36*v + 2*n ≤ 114*k + 6*u at primary
    rcases missing with ⟨contacts, cap⟩ | ⟨_, extra⟩
    · have bound : 22*v ≤ 73*k + 12*a := by omega
      omega
    · have bound := extra rfl
      omega
  have common : 11*v ≤ 36*k + u := by
    clear missing
    have small : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases small with rfl | rfl | rfl
    · change 126*v ≤ 420*k + 6*u at primary
      omega
    · change 96*v ≤ 318*k + 6*u at primary
      omega
    · change 66*v ≤ 216*k + 6*u at primary
      omega
  clear primary
  rcases missing with ⟨contacts, cap⟩ | ⟨cap, _⟩
  · have bound : 13*v ≤ 44*k + 2*a := by omega
    omega
  · omega

end Capacity16.Pencil8
