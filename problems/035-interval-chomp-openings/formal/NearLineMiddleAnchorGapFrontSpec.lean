import NearLineMiddleAnchorGapPlay
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

def HandleFront (a c : Nat) (P : Board) :=
  ∀ {Q}, Frame a c Q → (∀ i,i<c-2 → Q (a+i)) → above a Q%2=0 →
  (∀ z,a+k a c<z → z<2*a → Q z) →
  (∀ i,i<c-2 → (Q (2*a+i) ↔ P (2*a+i))) → (∀ z,Q z → z<2*a+k a c) →
  ∀ y, 0<y → y<c-2 → T a Q y%2=0 → won a c (cut a c Q (a+y))

def FrontLaw (a c : Nat) :=
  ∀ {P : Board} {x : Nat}, Frame a c P → 2≤x → x<c-3 → (∀ i,i<a → (P (a+i) ↔ i≠c-2)) →
  (∀ z,2*a≤z → (P z ↔ z<2*a+(c-2) ∧ z≠2*a+1 ∧ z≠2*a+x)) →
  (x=2 → HandleFront a c P) → Loss a c off P

end
end NearPass.Anchor.Gap
