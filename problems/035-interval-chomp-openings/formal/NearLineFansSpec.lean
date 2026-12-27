import NearLineMiddlePassSpec
namespace NearPass.Index.Early
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

def Stamp (a c : Nat) (P : Board) (n : Nat) :=
  (P (3*a-3) ↔ n%2=1) ∧ (P (3*a-2) ↔ n/2%2=1) ∧ (P (3*a-1) ↔ n/4%2=1) ∧
  (P (3*a) ↔ n/8%2=1) ∧ (P (3*a+(c-2)) ↔ n/16%2=1)

structure Gate (a c : Nat) (P : Board) extends Frame a c P where
  row : ∀ z, a≤z → z<3*a-3 → P z
  next : ∀ z, 3*a<z → z<4*a-3 → z≠3*a+(c-2) → P z

structure CloseCut (a c : Nat) : Prop where
  full : ∀ {P}, Gate a c P → Stamp a c P 31 →
    (goodAt a c off P (2*a+(k a c-3)) ↔ pop P (4*a+(c-2)) (4*a+(k a c-3))%2=0)
  short : ∀ {P n}, Gate a c P → Stamp a c P n → (n=16 ∨ n=19 ∨ n=22 ∨ n=28) →
    (∀ z,P z → 4*a≤z → 4*a+(k a c-3)≤z) → goodAt a c off P (2*a+(k a c-3))

end
end NearPass.Index.Early
