import NearLineMiddleAnchorSpec
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

def far (a c : Nat) (P : Board) := pop P (2*a+k a c) (3*a)

structure Packet (a c r : Nat) (P : Board) extends Frame a c P where
  high : ∀ i, c-3≤i → i<a → P (a+i)
  prefixB : ∀ i, i<r → P (a+i)
  lowC : ∀ i, i<k a c → (P (2*a+i) ↔ i<r)
  highC : ∀ i, i<c-1 → P (2*a+k a c+i) → ∀ j, j<c-2 → ¬P (a+j) → j≤i
  evenC : far a c P%2=0
  roof : ∀ i, P i → i<3*a+r

structure First (a c h : Nat) (P : Board) extends Packet a c h P where
  low : 1≤h
  top : h<c-3
  odd : h%2=1
  gap : ¬P (a+h)
  shifted : pairs P (a+h) (a+(c-3))
  blank : ¬P (3*a+(h-1))
  pairsD : pairs P (3*a) (3*a+(h-1))

structure Second (a c y r : Nat) (P : Board) extends Packet a c r P where
  low : 2≤r
  le : r≤y
  top : y<c-2
  even : y%2=0
  evenR : r%2=0
  gap : ¬P (a+y)
  first : ¬P (a+r)
  aligned : pairs P (a+2) (a+(y-2))
  pre : P (a+(y-2)) ∧ P (a+(y-1))
  shifted : pairs P (a+(y+1)) (a+(c-3))
  strip : pairs P (3*a) (3*a+min r (y-2))
  tail : r=y → P (3*a+(y-2)) ∧ ¬P (3*a+(y-1))

structure PacketFamily (a c : Nat) : Prop where
  first : ∀ {P h}, First a c h P → Loss a c off P
  second : ∀ {P y r}, Second a c y r P → Loss a c off P

end
end NearPass.Anchor
