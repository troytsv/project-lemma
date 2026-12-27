import FanFifthShut
import GapPassGuard
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Coast Coast.GapPass
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {g : Nat → Joint} {t n z : Nat} {b : Joint} {p : Tip}

theorem line (l : 3≤t) (h : t<3+2*m+3)
    (one : g 1=b) (low : ∀ i, 2≤i → i<t → g i=pair) (atT : g t=dropD)
    (high : ∀ i, t<i → i<3+2*m+3 → g i=behindH) (top : g (3+2*m+3)=pair)
    (odd : t%2=1 → p=neither ∧ b=pair) (even : t%2=0 → p=allTip ∧ b=dropD) :
    CrestRead.inside g p m (header m g 6)=1 := by
  have finish {j z} (e : 3+2*j<t)
      (r : (t%2=1 ∧ (z=119 ∨ z=682)) ∨ (t%2=0 ∧ (z=161 ∨ z=687))) :
      CrestRead.inside g p j z=1 := by
    rcases r with ⟨o,rfl|rfl⟩|⟨o,rfl|rfl⟩
    · obtain ⟨rfl,rfl⟩:=odd o
      apply drain _ _ _ one (fun i l h=>low i l (by omega)) <;> decide +kernel
    · obtain ⟨rfl,rfl⟩:=odd o
      apply drain _ _ _ one (fun i l h=>low i l (by omega)) <;> decide +kernel
    · obtain ⟨rfl,rfl⟩:=even o
      apply drain _ _ _ one (fun i l h=>low i l (by omega)) <;> decide +kernel
    obtain ⟨rfl,rfl⟩:=even o
    apply drain _ _ _ one (fun i l h=>low i l (by omega)) <;> decide +kernel
  rw [header,top]
  by_cases e : 3+2*m+2=t
  · rw [e,atT,low _ (by omega) (by omega)]
    exact finish (by omega) (.inl ⟨by omega,.inl (by decide +kernel)⟩)
  rw [high _ (by omega) (by omega)]
  by_cases z : 3+2*m+1=t
  · rw [z,atT]
    exact finish (by omega) (.inr ⟨by omega,.inl (by decide +kernel)⟩)
  rw [high _ (by omega) (by omega)]
  suffices ∀ j s, t≤3+2*j → 3+2*j≤3+2*m → s=163 ∨ s=683 →
      CrestRead.inside g p j s=1 from this m _ (by omega) (by omega) (.inl (by decide +kernel))
  intro j
  induction j with
  | zero =>
    intro s h _ v
    obtain ⟨rfl,rfl⟩:=odd (by omega)
    rw [CrestRead.inside,show 3=t by omega,atT,low 2 (by omega) (by omega),one]
    rcases v with rfl|rfl <;> decide +kernel
  | succ j ih =>
    intro s q r v
    rw [CrestRead.inside]
    by_cases y : 3+2*j+2=t
    · rw [y,atT,low _ (by omega) (by omega)]
      apply finish (by omega);left;refine ⟨by omega,.inr ?_⟩
      rcases v with rfl|rfl <;> decide +kernel
    rw [high _ (by omega) (by omega)]
    by_cases y : 3+2*j+1=t
    · rw [y,atT]
      apply finish (by omega);right;refine ⟨by omega,.inr ?_⟩
      rcases v with rfl|rfl <;> decide +kernel
    rw [high _ (by omega) (by omega)]
    apply ih _ (by omega) (by omega)
    rcases v with rfl|rfl <;> decide +kernel

private theorem inki {b : Prop} [Decidable b] : ink P z = decide b ↔ (P z ↔ b) :=
  Bool.eq_iff_iff.trans (by rw [onB, decide_eq_true_eq])
variable (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (a0 : P (4*a)) (h : ∀ i, 1≤i → i≤n → (P (3*a+k+i) ↔ i≠n))
include s f q0 a0 h

theorem reduceOff (l : x<a) (u : y≤1) (d : 2≤x) (w : x≤n ∨ k<x)
    (go : ∀ m, 3+2*m+3=n → ∀ g : Nat → Joint,
      (∀ j, 1≤j → j≤n → g j = ⟨false,decide (j≠x ∧ j≠y),
        decide ((k+j<x ∨ x<j) ∧ y<j ∧ j≠n), decide (k+j≠x)⟩) →
      CrestRead.inside g ⟨decide (y≠0),decide (y≠0),decide (y≠0 ∧ x≤n)⟩ m (header m g 6)=1) :
    Answer a c P (2*a+x) (2*a+y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine CrestRead.start s.toSize s.e f (by omega) (by omega) (by omega) (by omega)
    (by unfold D;omega) (by intro z b;unfold D;omega) ?_
  intro r m k₀ n₀
  let R := duo a c P (2*a+x) (2*a+y)
  have tp : Profile.tip a R=⟨decide (y≠0),decide (y≠0),decide (y≠0 ∧ x≤n)⟩ := by
    simp only [Profile.tip,Tip.mk.injEq,inki,R,duo,cut,D,q0,a0,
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


#print axioms reduceOff
end
end Screen.DuoPass.FanFifth
