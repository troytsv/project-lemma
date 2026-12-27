import NearLineMiddleProtectedHingeCover
import NearLineMiddleProtectedHingeBurstLast
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open OddFar

theorem Split.styleLow (s : Size a c) (u : Split a c r P)
    (x : P (2*a+i)) (h : r<i) (v : i+1<c-2) (e : i%2=0) :
    Style a c r (duo a c P (a+i) (a+i+1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := u.top
  have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (a+i) (a+i+1)
  have eq (z : Nat) (b : 2*a+k a c≤z) (d : z<3*a) :
      Q z ↔ P z ∧ 2*a+k a c+(i+1)≤z := by
    unfold Q;rw [duoEq];exact and_congr_right (fun _=>by unfold D;omega)
  change Style a c r Q
  rcases u.style with m|m|m
  · exact .inl (fun z j k p=>m _ j k p.1.1)
  · refine .inr (.inl ⟨fun p=>m.zero p.1.1,?_,fun p=>m.empty p.1.1,fun p=>m.next p.1.1,?_,
      m.center.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),?_⟩)
    · intro z h j w;rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),m.block _ h j w]
      exact and_congr_right (fun _=>by omega)
    · rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),m.last]
      exact and_congr_right (fun _=>by omega)
    intro p;have := (eq _ (by omega) (by omega)).mp p;omega
  obtain ⟨j,b,d⟩:=m.absent
  have jlater : ∀ z,2*a+k a c≤z → z<3*a → P z → 2*a+k a c+(i+1)≤z := by
    intro z l t p
    by_cases n : 2*a+k a c+(i+1)≤z
    · exact n
    have t' : i<j := Nat.lt_of_not_ge (fun n=>d (Hall.forced s u.toFrame x
      (by omega) (by omega) (by omega) (by omega)))
    exact False.elim (d (Hall.forced s u.toFrame p (by omega) (by omega) (by omega) (by omega)))
  refine .inr (.inr ⟨⟨i,by omega,fun y=>y.1.2 (.inl rfl)⟩,?_,?_,
    fun z h d p=>m.roof _ h d p.1.1⟩)
  · unfold Anchor.far;rw [popEq (Q:=P) (by intro z h d;rw [eq z h d];exact ⟨And.left,fun p=>⟨p,jlater z h d p⟩⟩)]
    exact m.even
  intro p;have d0:=d;obtain ⟨d,f,g⟩:=m.edge p.1.1
  have y : i+1≠c-3 := by
    intro k
    have t' : i<j := Nat.lt_of_not_ge (fun n=>d0 (Hall.forced s u.toFrame x (by omega) (by omega) (by omega) (by omega)))
    exact d0 (by rw [show j=c-3 by omega];exact g)
  exact ⟨d,fun v=>f v.1.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr g⟩
end
end NearPass.Hinge
