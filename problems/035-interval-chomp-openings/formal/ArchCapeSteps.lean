import ArchCapeDiagonal
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CapeRead
open Profile
set_option maxHeartbeats 700000
theorem endShort (m : Nat) {f : Nat → Joint} (x : f (3+2*m+4)=lastN)
    (u : ∀ i, 1≤i → i<3+2*m+4 → f i=solid) :
    inside f right m (header m f 3)=1 := by
  rw [header,x,u (3+2*m+3) (by omega) (by omega),u (3+2*m+2) (by omega) (by omega),
      u (3+2*m+1) (by omega) (by omega),show openAt lastN solid solid solid 3=290 by decide +kernel]
  exact constant (v:=solid) (w:=solid) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) fun i l h=>u i (by omega) (by omega)

theorem finalN (s : Size a c k n) (ev : n%2=1) (f : Room a c b P)
    (b₀ : 4*a≤b) : Answer a c P (2*a+k+n) (3*a+n) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  refine start s ev f (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z u; unfold D;omega) ?_
  intro r m l u
  let Q:=duo a c P (2*a+k+n) (3*a+n)
  have t : tip a Q=right := by
    unfold Q
    simp only [tip,right,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have z : ∀ i, n<i → i≤n+(0+2*r) → slot a Q i=both := by
    intro i x y;unfold Q
    simp only [slot,both,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have x : joint a k Q (3+2*m+4)=lastN := by
    unfold Q
    simp only [joint,lastN,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have v : ∀ i, 1≤i → i<3+2*m+4 → joint a k Q i=solid := by
    intro i d e;unfold Q
    simp only [joint,solid,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  change inside (joint a k Q) (tip a Q) m (header m (joint a k Q) (outside n (slot a Q) r 3))=1
  rw [t]
  cases r with
  | zero =>
    rw [outside,show beginAt 3=3 by decide +kernel]
    exact endShort m x v
  | succ r =>
    rw [fullTail r z]
    exact endA m x v

theorem laterD (s : Size a c k n) (ev : n%2=1) (f : Room a c b P)
    (b₀ : 4*a≤b) (v : n<j) (w : j≤k) (o : j%2=1) :
    Answer a c P (2*a+j) (3*a) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  refine start s ev f (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z u; unfold D;omega) ?_
  intro r m l u
  have t : tip a (duo a c P (2*a+j) (3*a))=noQ := by
    simp only [tip,noQ,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have x : slot a (duo a c P (2*a+j) (3*a)) j=dark := by
    simp only [slot,dark,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have b : ∀ i, n<i → i<j → slot a (duo a c P (2*a+j) (3*a)) i=both := by
    intro i d e
    simp only [slot,both,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have z : ∀ i, j<i → i≤n+(0+2*r) → slot a (duo a c P (2*a+j) (3*a)) i=lit := by
    intro i d e
    simp only [slot,lit,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  rw [t,single r v (by omega) x (by omega) b z]
  apply endB m
  intro i d e
  simp only [joint,first,Joint.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
  all_goals omega
#print axioms finalN
#print axioms laterD
end CapeRead
end
end Current.Wide.Arch

