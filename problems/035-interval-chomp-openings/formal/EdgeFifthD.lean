import EdgeFifthRead
namespace Current.Wide.Arch.EdgeFifth
open Interval Watch Profile CrestRead CoastPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable (s : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (f : Room a c (3*a) P) (lo : 2≤i) (hi : i≤n)
    (flag : j=n+2 ∨ j=k ∨ a≤j)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n)))))
include s e l w f lo hi flag q

theorem smallReply (u : i<t) (v : t<n) (choice : y=k ∧ t%2=0 ∨ y=k+n ∧ t%2=1) :
    Answer a c P (2*a+t) (2*a+y) := by
  have :=s.sum;have :=s.offset
  refine CrestRead.start s e f (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z b; unfold D;omega) ?_
  intro r m h b
  let R := board a c P t y
  have gd : ∀ z, z<a → (R (2*a+z) ↔ z≠t ∧ z≠y) := rowD f t y
  have gq (z) (h : z<a) : R (3*a+z) ↔ z<t ∧ z≠i ∨ y=k+n ∧ k+t<z ∧ z<k+n := by
    rw [show R=board a c P t y from rfl,rowQ s _ _ _ (by omega) (by omega) h q]
    constructor
    · rintro ⟨_,_,_,_,_⟩;omega
    intro p;exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩
  have tp : tip a R=right := by
    simp only [tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    refine ⟨(gd _ (by omega)).mpr (by omega),(gq _ (by omega)).mpr (by omega),?_⟩
    intro p;exact p.2 (by unfold D;omega)
  have slots : ∀ d, n<d → d≤k → d≠y → slot a R d=lit := by
    intro d d₁ d₂ d₃
    rw [slotLit,gq _ (by omega),gd _ (by omega)]
    omega
  change inside (joint a k R) (tip a R) m (header m (joint a k R) (outside n (slot a R) r 3))=1
  rw [tp]
  rcases choice with ⟨eq,p⟩|⟨rfl,p⟩
  · subst y
    have dk : slot a R k=dark := by
      simp only [slot,dark,Slot.mk.injEq,offB]
      rw [gq _ (by omega),gd _ (by omega)]
      omega
    rw [single r (by omega) (by omega) dk (by intro d l u;exact slots d l (by omega))]
    apply evenRead m lo u (by omega) p
    all_goals
      intros
      simp only [joint,pair,dropD,first,Joint.mk.injEq,onB,offB]
      refine ⟨?_,?_,?_,?_⟩
      all_goals try rw [Nat.add_assoc]
      all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]; omega
  rw [normal r (by intro d l u;exact slots d l (by omega) (by omega))]
  apply oddRead m lo u (by omega) p
  all_goals
    intros
    simp only [joint,pair,dropD,first,behindH,Joint.mk.injEq,onB,offB]
    refine ⟨?_,?_,?_,?_⟩
    all_goals try rw [Nat.add_assoc]
    all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]; omega
#print axioms smallReply
end
end Current.Wide.Arch.EdgeFifth
