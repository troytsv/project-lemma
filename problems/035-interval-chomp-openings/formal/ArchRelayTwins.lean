import ArchRelayBorder
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
def Portable (a c k n : Nat) := ∀ {P : Pos}, Ready a c P → (∀ x, P x → x≤4*a) →
  (∀ r m : Nat, n+(0+2*r)=k → 3+2*m+4=n →
    inside (joint a k P) (tip a P) m (header m (joint a k P) (outside n (slot a P) r 3))=1) →
    Loss a c off P

variable (s : Size a c n n) (h : Edge a c n P) (f : Portable a c n n)
include s h f

theorem pairD : Answer a c P (3*a) (2*a+1) := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.odd
  refine ⟨(h.points _ (by omega)).mpr (by omega),
    ⟨(h.points _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    f ((h.toReady.keep s (by omega)).keep s (by omega)) ?_ ?_⟩
  · intro z w
    by_cases u : 2*a≤z
    · have v:=(h.after u).mp w;unfold D at v;omega
    omega
  intro r m l u
  rw [show r=0 by omega,outside,show beginAt 3=3 by decide +kernel]
  have r₀ : tip a (duo a c P (3*a) (2*a+1))=noQ := by
    simp only [tip,noQ,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply h.yes <;> try unfold D) | (apply h.no <;> try unfold D)
    all_goals omega
  have r₁ : joint a n (duo a c P (3*a) (2*a+1)) (3+2*m+4)=pair := by
    simp only [joint,pair,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply h.yes <;> try unfold D) | (apply h.no <;> try unfold D)
    all_goals omega
  have r₂ : joint a n (duo a c P (3*a) (2*a+1)) 1=cross := by
    simp only [joint,cross,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply h.yes <;> try unfold D) | (apply h.no <;> try unfold D)
    all_goals omega
  have r₃ : joint a n (duo a c P (3*a) (2*a+1)) 2=dropD := by
    simp only [joint,dropD,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply h.yes <;> try unfold D) | (apply h.no <;> try unfold D)
    all_goals omega
  have r₄ : ∀ i, 3≤i → i<3+2*m+4 → joint a n (duo a c P (3*a) (2*a+1)) i=pair := by
    intro i j b
    simp only [joint,pair,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply h.yes <;> try unfold D) | (apply h.no <;> try unfold D)
    all_goals omega
  rw [r₀]
  exact twigD r₁ r₂ r₃ r₄
#print axioms pairD

theorem pairQ : Answer a c P (3*a+1) (2*a+n+n) := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.odd
  refine ⟨(h.points _ (by omega)).mpr (by omega),
    ⟨(h.points _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    f ((h.toReady.keep s (by omega)).keep s (by omega)) ?_ ?_⟩
  · intro z w
    by_cases u : 2*a≤z
    · have v:=(h.after u).mp w;unfold D at v;omega
    omega
  intro r m l u
  rw [show r=0 by omega,outside,show beginAt 3=3 by decide +kernel]
  have r₀ : tip a (duo a c P (3*a+1) (2*a+n+n))=right := by
    simp only [tip,right,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply h.yes <;> try unfold D) | (apply h.no <;> try unfold D)
    all_goals omega
  have r₁ : joint a n (duo a c P (3*a+1) (2*a+n+n)) (3+2*m+4)=lastN := by
    simp only [joint,lastN,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply h.yes <;> try unfold D) | (apply h.no <;> try unfold D)
    all_goals omega
  have r₂ : joint a n (duo a c P (3*a+1) (2*a+n+n)) 1=lastN := by
    simp only [joint,lastN,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply h.yes <;> try unfold D) | (apply h.no <;> try unfold D)
    all_goals omega
  have r₃ : joint a n (duo a c P (3*a+1) (2*a+n+n)) 2=dropD := by
    simp only [joint,dropD,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply h.yes <;> try unfold D) | (apply h.no <;> try unfold D)
    all_goals omega
  have r₄ : ∀ i, 3≤i → i<3+2*m+4 → joint a n (duo a c P (3*a+1) (2*a+n+n)) i=pair := by
    intro i j b
    simp only [joint,pair,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | (apply h.yes <;> try unfold D) | (apply h.no <;> try unfold D)
    all_goals omega
  rw [r₀]
  exact twigQ r₁ r₂ r₃ r₄
#print axioms pairQ

end Relay
end
end Current.Wide.Arch

