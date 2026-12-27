import EdgeFifthPairedBody
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CoastPass
noncomputable section
open Current.Wide.Arch
variable {a c k n i j r m x y t : Nat} {P : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-- When one Y point below j survives, closure fills the preceding P pair
and all later P positions. Reply by N₂, except at the last N where N₁ works. -/
theorem pairedAnswer (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (q2 : ¬P (3*a+2))
    (t : ∀ z, P z → z≤4*a ∨ (4*a+k+3≤z ∧ z<5*a)) (p : Y.Pairs a k m P)
    (u : j≤m) (g : ∃ i, 3≤i ∧ i<j ∧ P (4*a+k+i))
    (mode : j=m ∧ y=1 ∨ j<m ∧ y=2) : Answer a c P (2*a+k+j) (2*a+k+y) := by
  obtain ⟨i,il,iu,pt⟩:=g
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.odd;have :=s.e
  have fill (z) (l : j-1≤z) (u : z≤m) : P (3*a+z) := by
    have d : D a c (3*a+z) (4*a+k+i) := by unfold D;omega
    obtain ⟨h₁,h₂⟩:=(Gap.physicalD s.region).mp d
    exact f.ok.2 _ pt _ (fullAfter s.region (by omega : 2*a≤3*a) z) h₁ h₂
  have start : 4≤j := by omega
  clear pt il iu i
  obtain ⟨r,eq⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨b,len⟩:∃ b, 3+2*b+3=m := ⟨(m-6)/2,by omega⟩
  refine f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) ?_
  refine (lowerBoard s.toSize (CrestWord.certify eq len)
    ((f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega))
    ?_).mp (calculate.mpr ?_)
  · intro z h
    rcases t z h.1.1 with e|e
    · exact e
    exact False.elim (h.2 (by unfold D;omega))
  let R := Interval.duo a c P (2*a+k+j) (2*a+k+y)
  have gd (z) (v : z<a) : R (2*a+z) ↔ z≠k+j ∧ z≠k+y := by
    simp only [R,Interval.duo,cut,D,f.haveAt (2*a+z) (by omega) (by omega),true_and]
    omega
  have gq (z) (_v : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z<k+y := by
    constructor
    · intro h;exact ⟨h.1.1,by have :=h.2;unfold D at this;omega⟩
    exact fun v=>⟨⟨v.1,by unfold D;omega⟩,by unfold D;omega⟩
  have tp : Profile.tip a R=right := by
    simp only [Profile.tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    refine ⟨(gd _ (by omega)).mpr (by omega),(gq _ (by omega)).mpr ⟨q0,by omega⟩,?_⟩
    intro h;exact h.1.2 (by unfold D;omega)
  change CrestRead.inside (joint a k R) (Profile.tip a R) b
    (header b (joint a k R) (outside m (Profile.slot a R) r 3))=1
  have slots : outside m (Profile.slot a R) r 3=7 := by
    apply fullRun _ (.inl rfl)
    intro z l r
    simp only [Profile.slot,Profile.both,Slot.mk.injEq,onB]
    rw [gq _ (by omega),gd _ (by omega)]
    exact ⟨⟨p.mid _ l (by omega),by omega⟩,by omega⟩
  rw [tp,slots]
  exact pairBody s p (by omega) u fill len gd gq q1 q2 mode

theorem pairedNorth (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (q2 : ¬P (3*a+2))
    (t : ∀ z, P z → z≤4*a ∨ (4*a+k+3≤z ∧ z<5*a)) (p : Y.Pairs a k m P)
    (j : Nat) (_l : 1≤j) (u : j≤m) (g : ∃ i, 3≤i ∧ i<j ∧ P (4*a+k+i)) :
    ¬goodAt a c off P (2*a+k+j) := by
  by_cases e : j=m
  · exact (pairedAnswer s f q0 q1 q2 t p u g (.inl ⟨e,rfl⟩)).reject
  exact (pairedAnswer s f q0 q1 q2 t p u g (.inr ⟨by omega,rfl⟩)).reject
#print axioms pairedAnswer
#print axioms pairedNorth
end
end Screen.DuoPass.EdgeFifth
