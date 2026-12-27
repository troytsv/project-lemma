import FanFifthBank
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

def port (k m z : Nat) : Prop := z=2 ∨ z=3 ∨ z=k+m-1 ∨ z=k+m+1

theorem Bank.port (s : Bounds a c k m) (p : Bank a c k m i j P)
    (rangeX : x=2*a+(k+m) ∨ ∃ z,FanFifth.port k m z ∧ x=3*a+z)
    (win : ∀ R, Levee a c k m 1 R → R=Interval.duo a c P x (3*a+(m+1)) → Loss a c off R)
    (h : P x) : Answer a c P x (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.l;have :=p.u;have :=p.keys
  have a₁ : x=2*a+(k+m) ∨ x=3*a+2 ∨ x=3*a+3 ∨ x=3*a+(k+m-1) ∨ x=4*a := by
    rcases rangeX with r|⟨z,d,rfl⟩
    · exact .inl r
    unfold FanFifth.port at d;omega
  clear rangeX
  let R:=Interval.duo a c P x (3*a+(m+1))
  have q (z) (l:z<a) (u:z≤k+m-2) (d:z≠2) (e:z≠3) :
      R (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠m+1 := by
    unfold R Interval.duo cut
    rw [p.q _ l,and_iff_left (show ¬D a c x (3*a+z) by unfold D;omega),
      show ¬D a c (3*a+(m+1)) (3*a+z) ↔ z≠m+1 by unfold D;omega]
    omega
  refine ⟨h,⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,win R ?_ rfl⟩
  refine ⟨(p.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),?_,?_,
    (q 0 (by omega) (by omega) (by omega) (by omega)).mpr (by omega),?_,?_,?_,?_,?_,by omega⟩
  · intro z r;have :=p.t _ r.1.1
    apply Nat.le_of_not_gt;intro v
    exact r.2 (by unfold D;omega)
  · intro z l;exact ⟨⟨p.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · rw [q _ (by omega) (by omega) (by omega) (by omega)];omega
  · intro z l u;rw [q _ (by omega) (by omega) (by omega) (by omega)];omega
  · intro z l u;rw [q _ (by omega) (by omega) (by omega) (by omega)];omega
  · intro v;have :=(p.q _ (by omega)).mp v.1.1;omega
  refine popSingle (x:=m+1) (by omega) (by omega) ?_ ?_
  · unfold CrestPass.hole;rw [q _ (by omega) (by omega) (by omega) (by omega)];omega
  intro z l u h;unfold CrestPass.hole at h
  rw [q _ (by omega) (by omega) (by omega) (by omega)] at h;omega
#print axioms Bank.port
end
end Screen.DuoPass.FanFifth
