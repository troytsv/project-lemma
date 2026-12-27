import GapPassRead
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
set_option linter.unusedSimpArgs false
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

private theorem inki {b : Prop} [Decidable b] : ink P z = decide b ↔ (P z ↔ b) :=
  Bool.eq_iff_iff.trans (by rw [onB, decide_eq_true_eq])
variable (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (a0 : P (4*a)) (h : ∀ i, 1≤i → i≤n → P (3*a+k+i))
include s f q0 a0 h

theorem reducePair (l : x<a) (u : y≤1) (d : 2≤x) (w : x≤n ∨ k<x)
    (go : ∀ m, 3+2*m+3=n → ∀ g : Nat → Joint,
      (∀ j, 1≤j → j≤n → g j = ⟨false,decide (j≠x ∧ j≠y),
        decide ((k+j<x ∨ x<j) ∧ y<j), decide (k+j≠x)⟩) →
      inside g ⟨decide (y≠0),decide (y≠0),decide (y≠0 ∧ x≤n)⟩ m (header m g 6)=1) :
    Answer a c P (2*a+x) (2*a+y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine CrestRead.start s.toSize s.e f (by omega) (by omega) (by omega) (by omega)
    (by unfold D;omega) (by intro z b;unfold D;omega) ?_
  intro r m k₀ n₀
  let R := duo a c P (2*a+x) (2*a+y)
  have tp : tip a R=⟨decide (y≠0),decide (y≠0),decide (y≠0 ∧ x≤n)⟩ := by
    simp only [tip,Tip.mk.injEq,inki,R,duo,cut,D,q0,a0,
      f.haveAt (2*a) (by omega) (by omega),true_and]
    omega
  have z : ∀ j, n<j → j≤n+(1+2*r) → Profile.slot a R j=lit := by
    intro j p q
    refine slotLit.mpr ⟨?_,⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩
    intro v; exact v.2 (by unfold D;omega)
  rw [normal r z,tp]
  refine go _ n₀ _ ?_
  intro j l₁ u₁
  simp only [joint,Joint.mk.injEq]
  refine ⟨noPair (.inr (by unfold D;omega)),?_,?_,?_⟩
  all_goals
    apply Bool.eq_iff_iff.mpr
    rw [onB,decide_eq_true_eq]
    simp only [duo,cut,D,h j l₁ u₁,
      f.haveAt (2*a+j) (by omega) (by omega),f.haveAt (2*a+k+j) (by omega) (by omega),true_and]
    omega

theorem hit0 (l : 3≤t) (u : t<n) (o : t%2=0) :
    Answer a c P (2*a+(t)) (2*a+0) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine reducePair s f q0 a0 h (by omega) (by omega) (by omega) (by omega) ?_
  intro m b g e
  simp only [show t≤n by omega, show ¬k+t≤n by omega,decide_true,decide_false, and_true,and_false]
  apply cutWord choice0 l (by omega) o
  all_goals
    intros
    rw [e _ (by omega) (by omega)]
    simp only [behindH,pair,lastN,dropD,Joint.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,true_and]
    omega

theorem hit1 (l : 3≤t) (u : t<n) (o : t%2=1) :
    Answer a c P (2*a+(t)) (2*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine reducePair s f q0 a0 h (by omega) (by omega) (by omega) (by omega) ?_
  intro m b g e
  simp only [show t≤n by omega, show ¬k+t≤n by omega,decide_true,decide_false, and_true,and_false]
  apply cutWord choice1 l (by omega) o
  all_goals
    intros
    rw [e _ (by omega) (by omega)]
    simp only [behindH,pair,lastN,dropD,Joint.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,true_and]
    omega

theorem hit2 (l : 3≤t) (u : t<n) (o : t%2=1) :
    Answer a c P (2*a+(k+t)) (2*a+0) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine reducePair s f q0 a0 h (by omega) (by omega) (by omega) (by omega) ?_
  intro m b g e
  simp only [show t≤n by omega, show ¬k+t≤n by omega,decide_true,decide_false, and_true,and_false]
  apply cutWord choice2 l (by omega) o
  all_goals
    intros
    rw [e _ (by omega) (by omega)]
    simp only [behindH,pair,lastN,dropD,Joint.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,true_and]
    omega

theorem hit3 (l : 3≤t) (u : t<n) (o : t%2=0) :
    Answer a c P (2*a+(k+t)) (2*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine reducePair s f q0 a0 h (by omega) (by omega) (by omega) (by omega) ?_
  intro m b g e
  simp only [show t≤n by omega, show ¬k+t≤n by omega,decide_true,decide_false, and_true,and_false]
  apply cutWord choice3 l (by omega) o
  all_goals
    intros
    rw [e _ (by omega) (by omega)]
    simp only [behindH,pair,lastN,dropD,Joint.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,true_and]
    omega
#print axioms hit0
#print axioms hit1
#print axioms hit2
#print axioms hit3
end
end Screen.Coast.GapPass
