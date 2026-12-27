import ArchQuayTail
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Quay
open Profile CapeRead Relay
set_option maxHeartbeats 1500000
def endN : Joint := ⟨true,true,false,false⟩

theorem late (s : Size a c k n) (v : Portable a c k n) (h : Room a c b P)
    (u : 4*a≤b) (l : n<j) (r : j≤k) :
    Answer a c P (3*a+j) (2*a+k+n) := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.odd;have :=s.wide
  apply Quay.start s v h (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z d;unfold D;omega)
  intro t m e p
  have a₀ : tip a (duo a c P (3*a+j) (2*a+k+n))=right := by
    simp only [tip,right,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have a₁ : slot a (duo a c P (3*a+j) (2*a+k+n)) j=lit := by
    simp only [slot,lit,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have a₂ : ∀ i, n<i → i≤n+(0+2*t) → i≠j → slot a (duo a c P (3*a+j) (2*a+k+n)) i=both := by
    intro i d x z
    simp only [slot,both,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have a₃ : joint a k (duo a c P (3*a+j) (2*a+k+n)) (3+2*m+4)=endN := by
    simp only [joint,endN,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have a₄ : ∀ i, 1≤i → i<3+2*m+4 → joint a k (duo a c P (3*a+j) (2*a+k+n)) i=solid := by
    intro i d x
    simp only [joint,solid,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega

  rw [a₀,header,a₃,a₄ (3+2*m+3) (by omega) (by omega),a₄ (3+2*m+2) (by omega) (by omega),
      a₄ (3+2*m+1) (by omega) (by omega)]
  have z:=hole t (.inl rfl) l (by omega) a₁ a₂
  have y : ∀ t, t=10 ∨ t=11 → openAt endN solid solid solid t=290 := by
    rintro t (rfl|rfl) <;>decide +kernel
  rw [y _ z]
  exact uniformInner (x:=solid) (y:=solid) (by decide +kernel) (by decide +kernel)
    (a₄ 1 (by omega) (by omega)) (a₄ 2 (by omega) (by omega))
    fun i d x=>a₄ i (by omega) (by omega)
#print axioms late
def allTop : Tip := ⟨true,true,true⟩
def omit1 : Joint := ⟨false,true,true,true⟩

theorem earlyHigh (s : Size a c k n) (v : Portable a c k n) (h : Room a c b P)
    (u : 4*a<b) (w : n<k) (l : j=1 ∨ j=2) :
    Answer a c P (3*a+1) (3*a+k+j) := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.odd
  apply Quay.start s v h (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z d;unfold D;omega)
  intro t m e p
  have a₀ : tip a (duo a c P (3*a+1) (3*a+k+j))=allTop := by
    simp only [tip,allTop,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have a₁ : ∀ i, n<i → i≤n+(0+2*t) → slot a (duo a c P (3*a+1) (3*a+k+j)) i=both := by
    intro i d x
    simp only [slot,both,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega
  have a₂ : ∀ i, 3≤i → i≤3+2*m+4 → joint a k (duo a c P (3*a+1) (3*a+k+j)) i=solid := by
    intro i d x
    simp only [joint,solid,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
    all_goals omega

  rw [a₀,header,uniform t (by omega) a₁,a₂ (3+2*m+4) (by omega) (by omega),
      a₂ (3+2*m+3) (by omega) (by omega),a₂ (3+2*m+2) (by omega) (by omega),
      a₂ (3+2*m+1) (by omega) (by omega),show openAt solid solid solid solid 12=535 by decide +kernel]
  rcases l with l|l
  · have a₃ : joint a k (duo a c P (3*a+1) (3*a+k+j)) 1=pair := by
      simp only [joint,pair,Joint.mk.injEq]
      all_goals repeat' apply And.intro
      all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
      all_goals omega
    have a₄ : joint a k (duo a c P (3*a+1) (3*a+k+j)) 2=solid := by
      simp only [joint,solid,Joint.mk.injEq]
      all_goals repeat' apply And.intro
      all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
      all_goals omega
    exact uniformInner (x:=pair) (y:=solid) (by decide +kernel) (by decide +kernel) a₃ a₄
      fun i d v=>a₂ i d (by omega)
  · have a₃ : joint a k (duo a c P (3*a+1) (3*a+k+j)) 1=omit1 := by
      simp only [joint,omit1,Joint.mk.injEq]
      all_goals repeat' apply And.intro
      all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
      all_goals omega
    have a₄ : joint a k (duo a c P (3*a+1) (3*a+k+j)) 2=first := by
      simp only [joint,first,Joint.mk.injEq]
      all_goals repeat' apply And.intro
      all_goals first | (apply yesPair h <;> try unfold D) | (apply noPair; unfold D)
      all_goals omega
    exact uniformInner (x:=omit1) (y:=first) (by decide +kernel) (by decide +kernel) a₃ a₄
      fun i d v=>a₂ i d (by omega)
#print axioms earlyHigh
end Quay
end
end Current.Wide.Arch

