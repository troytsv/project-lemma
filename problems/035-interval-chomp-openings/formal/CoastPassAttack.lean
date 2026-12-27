import CoastPassRows
namespace Current.Wide.Arch.CoastPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n b x y i j r t : Nat} {P : Pos}
set_option maxHeartbeats 900000

variable (s : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (f : Room a c (3*a) P) (lo : 3≤i) (hi : i<n) (oi : i%2=1)
    (flag : j=k ∨ j=n-1 ∧ i<j ∨ i=n-1 ∧ k≤j)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n)))))
include s e l w f lo hi oi flag q


theorem attackEven (u : i<t) (v : t<n) (p : t%2=0) :
    Answer a c P (2*a+t) (2*a+k) := by
  have :=s.sum;have :=s.offset;have :=s.odd
  refine CrestRead.start s e f (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z b; unfold D;omega) ?_
  intro r m h b
  let R := board a c P t k
  have gd := rowD f t k
  have gq (z) (h : z<a) := rowQ s t k z (by omega) (by omega) h q
  have tp : tip a R=right := by
    simp only [tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    refine ⟨(gd _ (by omega)).mpr (by omega),(gq _ (by omega)).mpr ?_,?_⟩
    · exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩
    intro p;exact p.2 (by unfold D; omega)
  have dk : slot a R k=dark := by
    simp only [slot,R,dark,Slot.mk.injEq,offB]
    first | refine ⟨?_,?_,?_,?_⟩ | refine ⟨?_,?_⟩
    all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]
    all_goals first | exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩ | intro h; obtain ⟨_,_,_,_,_⟩:=h;omega
  have z : ∀ d, n<d → d≤n+(1+2*r) → d≠k → slot a R d=lit := by
    intro d d₁ d₂ d₃
    simp only [slot,R,lit,Slot.mk.injEq,onB,offB]
    first | refine ⟨?_,?_,?_,?_⟩ | refine ⟨?_,?_⟩
    all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]
    all_goals first | exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩ | intro h; obtain ⟨_,_,_,_,_⟩:=h;omega
  change inside (joint a k R) (tip a R) m (header m (joint a k R) (outside n (slot a R) r 3))=1
  rw [tp,single r (by omega) (by omega) dk z]
  apply readEven m lo oi u (by omega) p
  all_goals
    intros
    simp only [joint,R,pair,dropD,first,Joint.mk.injEq,onB,offB]
    refine ⟨?_,?_,?_,?_⟩
    all_goals try rw [Nat.add_assoc]
    all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]
    all_goals first | exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩
                    | intro h; obtain ⟨_,_,_,_,_⟩:=h;omega

theorem attackOdd (u : i<t) (v : t<n) (p : t%2=1) :
    Answer a c P (2*a+t) (2*a+(k+n)) := by
  have :=s.sum;have :=s.offset;have :=s.odd
  refine CrestRead.start s e f (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z b; unfold D;omega) ?_
  intro r m h b
  let R := board a c P t (k+n)
  have gd := rowD f t (k+n)
  have gq (z) (h : z<a) := rowQ s t (k+n) z (by omega) (by omega) h q
  have tp : tip a R=right := by
    simp only [tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    refine ⟨(gd _ (by omega)).mpr (by omega),(gq _ (by omega)).mpr ?_,?_⟩
    · exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩
    intro p;exact p.2 (by unfold D; omega)
  have z : ∀ d, n<d → d≤n+(1+2*r) → slot a R d=lit := by
    intro d d₁ d₂
    simp only [slot,R,lit,Slot.mk.injEq,onB,offB]
    first | refine ⟨?_,?_,?_,?_⟩ | refine ⟨?_,?_⟩
    all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]
    all_goals first | exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩ | intro h; obtain ⟨_,_,_,_,_⟩:=h;omega
  change inside (joint a k R) (tip a R) m (header m (joint a k R) (outside n (slot a R) r 3))=1
  rw [tp,normal r z]
  apply readOdd m lo oi u (by omega) p
  all_goals
    intros
    simp only [joint,R,pair,dropD,first,behindH,Joint.mk.injEq,onB,offB]
    refine ⟨?_,?_,?_,?_⟩
    all_goals try rw [Nat.add_assoc]
    all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]
    all_goals first | exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩
                    | intro h; obtain ⟨_,_,_,_,_⟩:=h;omega

#print axioms attackOdd
#print axioms attackEven
end
end Current.Wide.Arch.CoastPass
