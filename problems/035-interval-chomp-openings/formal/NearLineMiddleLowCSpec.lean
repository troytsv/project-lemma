import NearLineMiddlePassInitial
namespace NearPass
open Interval NearRim

def LowCLaw (a c : Nat) := ∀ {P i}, Band.Zone a c P → i<c-2 → (i≠1 ∨ P (3*a)) →
  goodAt a c off (cut a c P (2*a+i)) (a+(c-1)+2*(i/2))

def EvenLowC (a c : Nat) := ∀ {P i}, Band.Zone a c P → i<c-2 → i%2=0 →
  goodAt a c off (cut a c P (2*a+i)) (a+(c-1)+2*(i/2))

end NearPass
