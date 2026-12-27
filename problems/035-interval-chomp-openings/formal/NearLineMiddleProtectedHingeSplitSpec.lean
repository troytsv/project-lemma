import NearLineMiddlePassPairs
import NearLineMiddleAnchorPackets
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Shifted (a c : Nat) (P : Board) : Prop where
  zero : ¬P (2*a+k a c)
  block : pairs P (2*a+k a c+1) (3*a-4)
  empty : ¬P (3*a-4)
  next : ¬P (3*a-3)
  last : P (3*a-2) ↔ P (3*a-1)
  center : pairs P (a+(c-2)) (a+2*(c-1))
  full : P (2*a+k a c+1) → ∀ i,i<a → P (a+i)

structure Scatter (a c r : Nat) (P : Board) : Prop where
  absent : ∃ i,i<c-2 ∧ ¬P (a+i)
  even : Anchor.far a c P%2=0
  edge : P (3*a-2) → r=1 ∧ ¬P (3*a-1) ∧ P (a+(c-3))
  roof : ∀ z, 2*a+(c-2)≤z → z<2*a+k a c → ¬P z

def Style (a c r : Nat) (P : Board) :=
  (∀ z, 2*a+k a c≤z → z<3*a → ¬P z) ∨ Shifted a c P ∨ Scatter a c r P

structure Split (a c r : Nat) (P : Board) : Prop extends Frame a c P where
  pos : 0<r
  odd : r%2=1
  top : r<c-2
  row : ∀ i,i≤r → P (a+i)
  bp : pairs P (a+(r+1)) (a+(c-2))
  high : ∀ z,a+2*(c-1)≤z → z<2*a → P z
  center : pop P (a+(c-2)) (a+2*(c-1))%2=0
  cols : ∀ i,i<r → P (2*a+i)
  gap : ¬P (2*a+r)
  cp : pairs P (2*a+(r+1)) (2*a+k a c)
  strip : pairs P (3*a) (3*a+(r-1))
  bound : ∀ z,P z → z<3*a+(r-1)
  style : Style a c r P

def PunctureLaw (a c : Nat) := ∀ {P r x}, Split a c r P → 0<x → x<r →
  ¬goodAt a c off P (2*a+x)
def BurstLaw (a c : Nat) := ∀ {P r t}, Split a c r P → 2≤t → t<r → t%2=0 →
  Anchor.far a c (cut a c P (a+t))%2=0 →
  (¬P (3*a-2) ∨ ∀ i,i<c-2 → P (a+i)) → ¬goodAt a c off P (a+t)
def OddExitLaw (a c : Nat) := ∀ {P r t}, Split a c r P → 2≤t → t<r → t%2=0 →
  Anchor.far a c (cut a c P (a+t))%2=0 →
  P (3*a-2) → (∃ i, i<c-2 ∧ ¬P (a+i)) → ¬goodAt a c off P (a+t)

def SplitLaw (a c : Nat) := ∀ {P r}, Split a c r P → Loss a c off P
end
end NearPass.Hinge
