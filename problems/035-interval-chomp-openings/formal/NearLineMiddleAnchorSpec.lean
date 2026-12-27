import NearLineMiddlePassInitial
namespace NearPass
open Interval NearRim

def PacketLaw (a c : Nat) :=
  ∀ {P y}, Frame a c P → 2≤y → y<c-2 → y%2=0 →
    (∀ t, a≤t → t<2*a → P t) →
    (∀ t, 2*a≤t → t<3*a → (P t ↔ t≠3*a-2)) →
    (∀ t, 3*a≤t → t<3*a+y → P t) →
    goodAt a c off (cut a c P (a+y)) (3*a+(y-1))

end NearPass
