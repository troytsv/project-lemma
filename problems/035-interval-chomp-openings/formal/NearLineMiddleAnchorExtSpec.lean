import NearLineMiddleAnchorPackets
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
def Domino (P : Board) (l r : Nat) := ∃ x, l≤x ∧ x<r ∧ x%2=l%2 ∧
  pairs P l x ∧ ¬P x ∧ pairs P (x+1) r

namespace Spine

def Stock (a c : Nat) (P : Board) :=
  (∀ i, c-3≤i → i<a → P (a+i)) ∨
  ∃ u v, c-2≤u ∧ u<v ∧ v<2*(c-1) ∧ ∀ i, c-3≤i → i<a →
    (P (a+i) ↔ i≠u ∧ i≠v)

structure First (a c h : Nat) (P : Board) extends Frame a c P where
  low : 1≤h
  top : h≤c-3
  odd : h%2=1
  stock : Stock a c P
  prefixB : ∀ i, i<h → P (a+i)
  lowC : ∀ i, i<k a c → (P (2*a+i) ↔ i<h)
  highC : ∀ i, i<c-1 → P (2*a+k a c+i) → h≤i ∧
    ∀ j, j<c-2 → ¬P (a+j) → j≤i
  evenC : far a c P%2=0
  roof : ∀ i, P i → i<3*a+h
  shifted : pairs P (a+h) (a+(c-3))
  domino : Domino P (3*a) (3*a+h)

structure Second (a c y r : Nat) (P : Board) extends Frame a c P where
  low : 2≤r
  le : r≤y
  top : y<c-2
  even : y%2=0
  evenR : r%2=0
  stock : Stock a c P
  prefixB : ∀ i, i<r → P (a+i)
  lowC : ∀ i, i<k a c → (P (2*a+i) ↔ i<r)
  highC : ∀ i, i<c-1 → P (2*a+k a c+i) → ∀ j, j<c-2 → ¬P (a+j) → j≤i
  evenC : far a c P%2=0
  roof : ∀ i, P i → i<3*a+r
  gap : ¬P (a+y)
  first : ¬P (a+r)
  aligned : pairs P (a+2) (a+(y-2))
  pre : P (a+(y-2)) ∧ P (a+(y-1))
  shifted : pairs P (a+(y+1)) (a+(c-3))
  strip : pairs P (3*a) (3*a+min r (y-2))
  tail : r=y → P (3*a+(y-2)) ∧ ¬P (3*a+(y-1))

structure Law (a c : Nat) : Prop where
  first : ∀ {P h}, First a c h P → Loss a c off P
  second : ∀ {P y r}, Second a c y r P → Loss a c off P

end Spine

end
end NearPass.Anchor
