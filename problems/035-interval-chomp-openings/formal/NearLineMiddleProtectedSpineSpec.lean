import NearLineMiddlePassPairs
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Tail (a c h r : Nat) (P : Board) : Prop extends Frame a c P where
  kind : h=c-5 ∧ (r=h ∨ r=h+1) ∨ h=c-3 ∧ r=h
  row : ∀ i, i<a → (P (a+i) ↔ i≠h ∧ i≠a-1)
  c0 : P (2*a)
  c1 : P (2*a+1)
  aligned : pairs P (2*a+2) (2*a+(h-1))
  tip : P (2*a+(h-1))
  far : P (2*a+k a c+r)
  roof : ∀ z, P z → z<2*a+h ∨ z=2*a+k a c+r

structure Long (a c : Nat) (P : Board) : Prop extends Frame a c P where
  prefixB : ∀ i, i<a → P (a+i)
  prefixC : ∀ i, i<c-3 → P (2*a+i)
  gap : ¬P (2*a+(c-3))
  aligned : pairs P (2*a+(c-2)) (2*a+2*(c-1))
  even : pop P (2*a+2*(c-1)) (3*a-3)%2=0
  guard : P (2*a+k a c+1) → (P (3*a-5) ↔ P (3*a-4))
  noJ : ¬P (3*a-3)
  last : P (3*a-2) ↔ P (3*a-1)
  strip : pairs P (3*a) (3*a+(c-4))
  roof : ∀ z, P z → z<3*a+(c-4)

def TailLaw (a c : Nat) := ∀ {h r P}, Tail a c h r P → Loss a c off P
def LongLaw (a c : Nat) := ∀ {P}, Long a c P → Loss a c off P
end
end NearPass.SpineBand
