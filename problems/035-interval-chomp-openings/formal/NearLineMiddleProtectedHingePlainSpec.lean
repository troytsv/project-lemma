import NearLineMiddleProtectedHingeSplitSpec
import NearLineMiddleHallRows
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure PlainW (a c r : Nat) (P : Board) extends Frame a c P where
  pos : 0<r
  odd : r%2=1
  top : r<c-2
  row : ∀ i,i≤r → P (a+i)
  bp : pairs P (a+(r+1)) (a+(c-2))
  last : P (2*a-1)
  prev : P (2*a-2)
  nb : above a P%2=1
  cols : ∀ i,i<r → P (2*a+i)
  gap : ¬P (2*a+r)
  cp : pairs P (2*a+(r+1)) (2*a+k a c)
  roof : ∀ z,P z → z<2*a+k a c

def PlainLaw (a c : Nat) := ∀ {P r}, PlainW a c r P → Loss a c off P
def MidLaw (a c : Nat) := ∀ {P r i}, Split a c r P → P (a+i) → c-2≤i → i<k a c →
    T a (cut a c P (a+i)) a%2≠1 → Hall.Answer a c (Split a c r) (cut a c P (a+i))
end
end NearPass.Hinge
