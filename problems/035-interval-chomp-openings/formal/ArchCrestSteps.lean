import ArchCrestDiagonal
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CrestRead
open Profile
set_option maxHeartbeats 700000
theorem initialD (s : Size a c k n) (ev : n%2=0) (f : Room a c b P)
    (b₀ : 3*a+n≤b) : Answer a c P (2*a) (2*a+n) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  refine start s ev f (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z u; unfold D;omega) ?_
  intro r m l u
  have t : tip a (duo a c P (2*a) (2*a+n))=neither := by
    simp only [tip,neither,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega

  have z : ∀ i, n<i → i≤n+(1+2*r) → slot a (duo a c P (2*a) (2*a+n)) i=lit := by
    intro i x y
    simp only [slot,lit,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  rw [t,normal r z]
  apply endA m
  · simp only [joint,dropD,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  intro i d e
  simp only [joint,pair,Joint.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
  all_goals omega

theorem laterEven (s : Size a c k n) (ev : n%2=0) (f : Room a c b P)
    (b₀ : 3*a+n≤b) (v : n<j) (w : j≤k) : Answer a c P (2*a+j) (2*a) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  refine start s ev f (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z u; unfold D;omega) ?_
  intro r m l u
  have t : tip a (duo a c P (2*a+j) (2*a))=neither := by
    simp only [tip,neither,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega

  have x : slot a (duo a c P (2*a+j) (2*a)) j=dark := by
    simp only [slot,dark,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have z : ∀ i, n<i → i≤n+(1+2*r) → i≠j →
      slot a (duo a c P (2*a+j) (2*a)) i=lit := by
    intro i b d e
    simp only [slot,lit,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  rw [t,single r v (by omega) x z]
  apply endB m
  intro i α β
  simp only [joint,pair,Joint.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
  all_goals omega

theorem laterOdd (s : Size a c k n) (ev : n%2=0) (f : Room a c b P)
    (b₀ : 3*a+n≤b) (v : n<j) (w : j≤k) : Answer a c P (2*a+j) (2*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  refine start s ev f (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z u; unfold D;omega) ?_
  intro r m l u
  have t : tip a (duo a c P (2*a+j) (2*a+1))=right := by
    simp only [tip,right,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega

  have x : slot a (duo a c P (2*a+j) (2*a+1)) j=dark := by
    simp only [slot,dark,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have z : ∀ i, n<i → i≤n+(1+2*r) → i≠j →
      slot a (duo a c P (2*a+j) (2*a+1)) i=lit := by
    intro i b d e
    simp only [slot,lit,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  rw [t,single r v (by omega) x z]
  apply endC m
  · simp only [joint,dropD,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  intro i α β
  simp only [joint,pair,Joint.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
  all_goals omega

#print axioms initialD
#print axioms laterEven
#print axioms laterOdd
end CrestRead
end
end Current.Wide.Arch

