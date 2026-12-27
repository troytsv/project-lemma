import FanFifthEndCrown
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

theorem Arc.one (s : Bounds a c k m) (p : Arc a c k m i j v P) :
    Answer a c P (3*a+1) (2*a+(k+m)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have l:=p.l;have u:=p.u;have e:=p.odd;have b:=p.key;have v':=p.mark
  let R:=Interval.duo a c P (3*a+1) (2*a+(k+m))
  have t : j≥m-1 ∧ j<k+m := by omega
  clear b
  have d (z) (b:z<a) : R (2*a+z) ↔ z≠k+m := by
    unfold R Interval.duo cut D;rw [and_iff_right (p.f.haveAt _ (by omega) (by omega))];omega
  have q (z) (b:z≤a) : R (3*a+z) ↔
      z≠1 ∧ z≠i ∧ z≠j ∧ z<k+m ∧ (v=0 ∨ z≠3 ∧ z≠v) := by
    unfold R Interval.duo cut
    rw [p.q _ b,show ¬D a c (3*a+1) (3*a+z) ↔ z≠1 by unfold D;omega,
      show ¬D a c (2*a+(k+m)) (3*a+z) ↔ z<k+m by unfold D;omega];omega
  refine ⟨(p.q 1 (by omega)).mpr (by omega),
    ⟨p.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  have f : Ready a c R:=(p.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega)
  have cap (z) (h:R z) : z≤4*a := by
    apply Nat.le_of_not_gt;intro w
    exact h.1.2 (by
      by_cases r:z=4*a+1
      · unfold D;omega
      have :=p.cap _ h.1.1 (by omega);unfold D;omega)
  obtain ⟨r,w⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,b⟩:∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  refine (lowerBoard s.toSize (CrestWord.certify w b) f cap).mp (calculate.mpr ?_)
  have tipEq : Profile.tip a R=right := by
    simp only [Profile.tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by rfl,show 3*a=3*a+0 by rfl,show 4*a=3*a+a by omega,
      d 0 (by omega),q 0 (by omega),q a (by omega)];omega
  rw [tipEq]
  apply p.run s _ _ b
  · intro z l u
    simp only [joint,ridge,Joint.mk.injEq,Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨Bool.eq_iff_iff.mpr ?_,onB.mpr ((d _ (by omega)).mpr (by omega)),
      Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
    all_goals simp only [onB,decide_eq_true_eq,d _ (by omega : k+z<a),q _ (by omega : z≤a),
      q _ (by omega : k+z≤a)] <;> omega
  have e : pop (CrestPass.hole a R) (m+1) (k+1) = if m<j ∧ j≤k then 1 else 0 := by
    split
    · apply popSingle (x:=j) (by omega) (by omega)
      · unfold CrestPass.hole;rw [q _ (by omega)];omega
      intro z l u t;unfold CrestPass.hole at t;rw [q _ (by omega)] at t;omega
    apply pop0;intro z l u h;exact h ((q _ (by omega)).mpr (by omega))
  rw [←e,←w,←Nat.zero_add (pop _ _ _)]
  refine runOut r (.head _) (by omega) ?_ ?_
  · intro j b c
    unfold Profile.slot
    rw [onB.mpr ((d j (by omega)).mpr (by omega))]
    cases ink R (3*a+j) <;> decide
  rw [w,e];split <;>omega
#print axioms Arc.one
end
end Screen.DuoPass.FanFifth
