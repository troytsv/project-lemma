import NearLineMiddleAnchorPenActive
import NearLineMiddleLowCWideDone
import NearLineEdgeHingeSpec
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Center (a c l : Nat) (P : Board) extends Frame a c P where
  pos : 0<l
  odd : l%2=1
  top : l<c-3
  low : ∀ i, i<c-2 → P (a+i)
  mid : pairs P (a+(c-2)) (a+k a c)
  high : ∀ z, a+k a c≤z → z<2*a → (P z ↔ z≠a+k a c)
  front : ∀ i, i<l → P (2*a+i)
  hole : ¬P (2*a+l)
  even : T a P (c-2)%2=0
  edge : l=1 → P (2*a+(c-3))
  extra : pairs P (2*a+(c-2)) (2*a+k a c)
  roof : ∀ z, P z → z<2*a+k a c

def Handle (a c : Nat) (P : Board) := ∀ {Q}, Center a c 1 Q →
  (∀ i,i<c-2 → (Q (2*a+i) ↔ P (2*a+i))) →
  ∀ y, 0<y → y<c-2 → T a Q y%2=0 → won a c (cut a c Q (a+y))

def CenterLaw (a c : Nat) := ∀ {l P}, Center a c l P → (l=1 → Handle a c P) → Loss a c off P
end
end NearPass.Anchor.Gap
