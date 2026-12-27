import ArchRoom
import ArchCapeRead
import ArchCapeTail
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CapeRead
open Profile
set_option maxHeartbeats 700000

theorem start (s : Size a c k n) (ev : n%2=1) (f : Room a c b P)
    (lx : 2*a≤x) (ux : x<b) (ly : 2*a≤y) (uy : y<b) (d : ¬D a c x y)
    (cover : ∀ z, 4*a<z → D a c x z ∨ D a c y z)
    (q : ∀ r m, n+(0+2*r)=k → 3+2*m+4=n →
      inside (joint a k (duo a c P x y)) (tip a (duo a c P x y)) m
      (header m (joint a k (duo a c P x y)) (outside n (slot a (duo a c P x y)) r 3))=1) :
    Answer a c P x y := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  obtain ⟨r,l⟩:∃ r, n+(0+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,u⟩:∃ m, 3+2*m+4=n := ⟨(n-(3+4))/2,by omega⟩
  exact f.pairOn lx ux ly uy d (f.returned s (CapeWord.certify l u) lx ly cover
    (calculate.mpr (q _ _ l u)))

theorem diagonal (s : Size a c k n) (ev : n%2=1) (f : Room a c b P)
    (b₀ : 4*a≤b) (v : 1≤j) (w : j≤n) :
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
  have z : ∀ i, n<i → i≤n+(0+2*r) → slot a (duo a c P (2*a+j) (3*a)) i=lit := by
    intro i x y
    simp only [slot,lit,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  rw [t,normal r z]
  apply through m v (by omega)
  constructor
  · intro i x y
    simp only [joint,behindH,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  · intro i x y
    simp only [joint,dropD,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  intro i x y
  simp only [joint,first,Joint.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | (apply yesPair f <;> try unfold D) | (apply noPair; unfold D)
  all_goals omega
#print axioms diagonal
end CapeRead
end
end Current.Wide.Arch

