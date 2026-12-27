import EdgeFifthShiftRead
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Line.presentTwo (s : Bounds a c k m) (p : Line a c k m u P)
    (_h : 2<u) (early : P (3*a+3)) (odd : mass a k P (m-2)%2=1) :
    Answer a c P (3*a+2) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  let R:=Interval.duo a c P (3*a+2) (3*a+(m+1))
  refine ⟨p.q2,⟨p.center _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  have f : Room a c (3*a) R:=kept s.toSize p.f (by omega) (by omega)
  have cap (z) (v : R z) : z≤4*a :=
    (p.stop z v.1.1).resolve_right fun t=>v.2 (by unfold D;omega)
  have q (z) (l : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠2 ∧ z≠m+1 := by
    unfold R Interval.duo cut D
    rw [and_assoc];apply and_congr_right;intro _;omega
  have z : R (3*a) := (q 0 (by omega)).mpr ⟨p.q0,by omega⟩
  have t : R (4*a) := ⟨⟨p.top,by unfold D;omega⟩,by unfold D;omega⟩
  have v : pop (CrestPass.hole a R) (m+1) (k+1)=1 := by
    apply popSingle (x:=m+1) (by omega) (by omega)
    · exact fun x=>x.2 (.inl rfl)
    intro z l r a
    exact Classical.byContradiction fun g=>a ((q z (by omega)).mpr ⟨p.center _ (by omega) (by omega),
      by omega,g⟩)
  have top (i) (h : m-1≤i) (l : i≤m) : joint a k R i=first := by
    simp only [joint,first,Joint.mk.injEq,onB,offB]
    rw [Nat.add_assoc (3*a) k]
    exact ⟨(q i (by omega)).mpr ⟨p.center _ (by omega) (by omega),by omega⟩,
      f.haveAt _ (by omega) (by omega),fun w=>p.gap _ h l w.1.1,f.haveAt _ (by omega) (by omega)⟩
  have bot (i) (l : 1≤i) (b : i≤2) : joint a k R i=behindH := by
    simp only [joint,behindH,Joint.mk.injEq,onB,offB]
    rw [Nat.add_assoc (3*a) k]
    refine ⟨?_,f.haveAt _ (by omega) (by omega),(q _ (by omega)).mpr ?_,f.haveAt _ (by omega) (by omega)⟩
    · intro w
      rcases show i=1 ∨ i=2 by omega with rfl|rfl
      · exact p.q1 w.1.1
      exact w.1.2 (.inl rfl)
    exact ⟨p.center _ (by omega) (by omega),by omega⟩
  refine readBoard (P:=R) s.toSize s.e (by omega) f z cap (by omega) ?_
  intro n r len u mid
  rw [onB.mpr t]
  rw [v] at u
  refine earlyRead (top m (by omega) (by omega)) (top _ (by omega) (by omega)) len
    (by simp [rim] at u;omega) mid (bot 1 (by omega) (by omega)) (bot 2 (by omega) (by omega))
    ((q 3 (by omega)).mpr ⟨early,by omega⟩) ?_
  rw [massEq (Q:=P)];exact odd
  intro z l
  exact ⟨fun w=>w.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
#print axioms Line.presentTwo
end
end Screen.DuoPass.EdgeFifth.Solo
