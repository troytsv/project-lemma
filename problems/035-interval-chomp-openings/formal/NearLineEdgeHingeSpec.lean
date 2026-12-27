import NearLineMiddleProtectedHingeSplitSpec
import NearLineMiddleAnchorExtSpec
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000


structure Stock (a c e : Nat) (P : Board) : Prop where
  pos : 1≤e
  stop : e≤c-3
  odd : e%2=1
  edge : P (a+e)
  aligned : pairs P (a+(e+1)) (a+(c-2))
  center : pop P (a+(c-2)) (a+2*(c-1))%2=0
  high : ∀ z,a+2*(c-1)≤z → z<2*a → P z

structure First (a c h e : Nat) (P : Board) : Prop extends Frame a c P where
  low : 1≤h
  top : h≤e
  odd : h%2=1
  stock : Stock a c e P
  prefixB : ∀ i, i<h → P (a+i)
  lowC : ∀ i, i<k a c → (P (2*a+i) ↔ i<h)
  highC : ∀ i, i<c-1 → P (2*a+k a c+i) → h≤i ∧
    ∀ j, j<c-2 → ¬P (a+j) → j≤i
  evenC : far a c P%2=0
  roof : ∀ i, P i → i<3*a+h
  shifted : pairs P (a+h) (a+e)
  domino : Domino P (3*a) (3*a+h)

def OddPuncture (a c : Nat) := ∀ {P h e x}, First a c h e P → 0<x → x<h → x%2=1 →
  ¬goodAt a c off P (2*a+x)

def EvenPuncture (a c : Nat) := ∀ {P r x}, Split a c r P → 0<x → x<r → x%2=0 →
  ¬goodAt a c off P (2*a+x)
end
end NearPass.Hinge.Parcel
