import EdgeFifthNRead
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠1 ∧ z≠k+m ∧ (z≠k+m-1 ∨ P (4*a))))
    (cap : ∀ z, P z → z≤4*a)
include s f q cap

theorem nOpen (p : ¬P (4*a)) :
    Answer a c P (2*a+k+m) (3*a+(m-1)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.odd;have :=s.e
  obtain ⟨r,eq⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨b,len⟩:∃ b, 3+2*b+3=m := ⟨(m-6)/2,by omega⟩
  refine ⟨f.haveAt _ (by omega) (by omega),⟨(q _ (by omega)).mpr ⟨by omega,by omega,.inl (by omega)⟩,
    by unfold D;omega⟩,?_⟩
  refine (lowerBoard s.toSize (CrestWord.certify eq len)
    ((f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega))
    (fun z h=>cap z h.1.1)).mp (calculate.mpr ?_)
  let R := Interval.duo a c P (2*a+k+m) (3*a+(m-1))
  have gd (z) (v : z<a) : R (2*a+z) ↔ z≠k+m := by
    simp only [R,Interval.duo,cut,D,f.haveAt (2*a+z) (by omega) (by omega),true_and]
    omega
  have gq (z) (v : z<a) : R (3*a+z) ↔ z≠1 ∧ z≠m-1 ∧ z<k+m-1 := by
    simp only [R,Interval.duo,cut,D,q z v,p,or_false]
    omega
  have tp : tip a R=right := by
    simp only [tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    refine ⟨(gd _ (by omega)).mpr (by omega),(gq _ (by omega)).mpr (by omega),?_⟩
    intro p;exact p.1.2 (by unfold D;omega)
  change inside (joint a k R) (tip a R) b (header b (joint a k R) (outside m (Profile.slot a R) r 3))=1
  clear q cap f s
  have slots : outside m (Profile.slot a R) r 3=7 := by
    apply fullRun _ (.inl rfl)
    intro i l u
    simp only [Profile.slot,Profile.both,Slot.mk.injEq,onB]
    rw [gq _ (by omega),gd _ (by omega)]
    omega
  clear p
  rw [tp,slots,header]
  have ne : joint a k R (3+2*b+3)=notch ∧ joint a k R (3+2*b+2)=pair ∧
        joint a k R (3+2*b+1)=solid := by
      simp only [joint,notch,pair,solid,Joint.mk.injEq,onB,offB]
      refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
      all_goals try rw [Nat.add_assoc]
      all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]; omega
  rw [ne.1,ne.2.1,ne.2.2]
  refine constant (v:=solid) (w:=behindH) (by decide +kernel) (by decide +kernel) ?_ ?_
  all_goals
    intros
    simp only [joint,behindH,solid,Joint.mk.injEq,onB,offB]
    refine ⟨?_,?_,?_,?_⟩
    all_goals try rw [Nat.add_assoc]
    all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]; omega
#print axioms nOpen
end
end Screen.DuoPass.EdgeFifth
