import FanFifthEndQuarters
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

open FifthHigh
theorem Port.high (s : Bounds a c k m) (g : Port a c k m i j P)
    (p : P x) (b : 3*a<x) (u : x<4*a) (q : cut a c P x y) (d : 4*a<y) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨l,h,v,w⟩:=g.cap _ q.1 d
  have e:=q.2;unfold D at e
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have :=(g.q z (by omega)).mp p
  by_cases ez:i=3 ∧ z=k+(m-1)
  · obtain ⟨rfl,rfl⟩:=ez;exact (g.dark s).reject
  let R:=Interval.duo a c P (3*a+z) (3*a+(m+1))
  have du : 2≤z ∧ z<m-1 ∨ k+6≤z ∧ z<k+m := by omega
  have sv : i=3 → z≠k+(m-1) ∧ z≠m-2 := by omega
  clear l h v w e ez
  have h : CutFlow a c k m z i j R := by
    refine ⟨kept s.toSize g.f (by omega) (by omega),?_,g.par,.inr ⟨du,by omega,by omega⟩,sv,?_⟩
    · intro t r;apply Nat.le_of_not_gt;intro h
      have :=g.cap _ r.1.1 h
      exact r.2 (by unfold D;omega)
    intro y t
    have m1 : ¬D a c (3*a+z) (3*a+y) ↔ y≠z := by unfold D;omega
    have m2 : ¬D a c (3*a+(m+1)) (3*a+y) ↔ y≠m+1 := by unfold D;omega
    unfold R Interval.duo cut
    rw [m1,m2,g.q _ t,or_iff_right (by omega : z≠0)]
    simp only [and_assoc]
  have par:=g.par
  have ans : Answer a c P (3*a+z) (3*a+(m+1)) :=
    ⟨p,⟨(g.q (m+1) (by omega)).mpr (by omega),by unfold D;omega⟩,h.loss s⟩
  exact ans.reject
#print axioms Port.high

end
end Screen.DuoPass.FanFifth

