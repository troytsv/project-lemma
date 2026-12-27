import LastFrontMarks
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000


def RLaw (a c m : Nat) : Prop :=
  ∀ {P : Board} (r : Nat), r<4 → Current a c (2*m) m P →
    (∀ z,z<m-2 → P z) → (∀ z,2*m-2≤z → z<2*m+2 → P z) → P (a-1) → (P a ∨ P (a+1)) →
    (goodAt a c (wake a (2*m) m) P (2*m-2+r) ↔
      pop P a (6*m-2+r)%2=1 ∧ pop P (9*m-2+r) (10*m-2+r)%2=0)

namespace LastCut
def PTest (a c m : Nat) : Prop :=
  ∀ {P : Board} {i : Nat}, Current a c (2*m) m P → (∀ z,z<m-2 → P z) → P (a-1) → i<m-2 →
    (goodAt a c (wake a (2*m) m) P i ↔ Wn a P 0 i%2=1 ∧
      pop P (2*a-m+i) (2*a+i)%2=0 ∧ ∃ j,j<i ∧ P (a+j) ∧ (∀ z,z<j → ¬P (a+z)) ∧
       (pop P (2*m-2) (2*m+2)+(m-4-j)+(if j=0 then 1 else 0))%2=0)
end LastCut
end
end EvenG.LastFront
