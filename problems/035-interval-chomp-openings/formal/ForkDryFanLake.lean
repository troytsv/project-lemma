import ForkDryFanHigh
import FanFifthBankJoin
namespace Screen.DuoPass.FanFifth.WideSplit
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t : Nat} {P Q F : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

open EdgeFifth.Solo
structure Lake (a c k m i j : Nat) (P : Board) : Prop where
  keys : i=3 ∧ j=2
  l : 2≤j
  u : j<i
  f : Room a c (3*a) P
  q : ∀ z, z<a → (P (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ (z<k+m-1 ∨ z=k+m-1 ∧ P (4*a)))
  t : tailOnly a k m i P
  e : pop P (4*a+k+i+1) (4*a+k+m)%2=0

  top : P (4*a)

theorem Lake.even (s : Bounds a c k m) (p : Lake a c k m i j P)
    (same : ∀ z, 2≤z → z≤m-3 → (Q (3*a+z) ↔ P (3*a+z))) :
    pop Q (3*a+2) (3*a+(m-3)+1)%2=0 := by
  have :=s.l;have :=s.w;have :=s.e;have :=s.sum;have :=s.offset
  have :=p.l;have :=p.u;have :=p.keys
  have g : pop Q (3*a+2) (3*a+(m-3)+1)+2=3*a+(m-3)+1-(3*a+2) := by
    refine pairPop (i:=3*a+i) (j:=3*a+j) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    intro v b t;obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤v)
    rw [same _ (by omega) (by omega),p.q _ (by omega)];omega
  omega

theorem Lake.q0 (s : Bounds a c k m) (p : Lake a c k m i j P) : P (3*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.l;have :=p.u
  exact (p.q 0 (by omega)).mpr (by omega)

theorem Lake.short (s : Bounds a c k m) (p : Lake a c k m i j P) :
    Loss a c off (GapPass.short a P) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have f:=GapPass.shorten p.f
  have q (z) (h:z<a) : GapPass.short a P (3*a+z) ↔
      z≠1 ∧ z≠i ∧ z≠j ∧ (z<k+m-1 ∨ z=k+m-1 ∧ P (4*a)) := by
    unfold GapPass.short;rw [and_iff_left (by omega),p.q _ h]
  refine Levee.quiet s ?_ (f.haveAt _ (by omega) (by omega)) ?_ (p.even s (by
    intro z l u;exact and_iff_left (by omega)))
  · refine ⟨f.toReady,fun _ h=>h.2,fun _ _=>f.haveAt _ (by omega) (by omega),
      ⟨p.q0 s,by omega⟩,?_,?_,?_,?_,?_,by omega⟩
    · rw [q _ (by omega)];omega
    · intro z l u;rw [q _ (by omega)];omega
    · intro z l u;rw [q _ (by omega)];omega
    · rw [q _ (by omega)];omega
    apply pop0;intro z l u h;exact h ((q _ (by omega)).mpr (by omega))
  rw [q _ (by omega),show k+(m-1)=k+m-1 by omega];unfold GapPass.short;by_cases g:P (4*a) <;> simp [g] <;> omega

theorem Lake.port (s : Bounds a c k m) (p : Lake a c k m i j P)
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

theorem Lake.a0 (s : Bounds a c k m) (p : Lake a c k m i j P) (a0:P (4*a)) :
    Answer a c P (4*a) (3*a+(m+1)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  refine p.port s (.inr ⟨k+m+1,.inr (.inr (.inr rfl)),by omega⟩) ?_ a0
  rintro R w rfl
  refine w.high s ⟨⟨p.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_
    (fun h=>h.1.2 (.inl rfl)) (p.even s (by
    intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩))
  exact ⟨⟨(p.q _ (by omega)).mpr ⟨by omega,by omega,by omega,.inr ⟨by omega,a0⟩⟩,
    by unfold D;omega⟩,by unfold D;omega⟩


theorem Lake.north (s : Bounds a c k m) (p : Lake a c k m i j P) {t:Nat} (l:i<t)  (u:t≤m) :
    ¬goodAt a c off P (2*a+(k+t)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have h1 : ¬P (3*a+1) := by rw [p.q _ (by omega)];omega
  have d:=p.even (Q:=P) s (fun _ _ _=>Iff.rfl)
  by_cases v:t<m
  · exact (northN s p.f (p.q0 s) h1 (by omega) v ((p.q _ (by omega)).mpr (by omega))
      (fun _ _ _=>(p.q _ (by omega)).mpr (by omega)) false d).reject
  obtain rfl:t=m:=by omega
  exact (northM s p.f (p.q0 s) h1
      ((p.q _ (by omega)).mpr ⟨by omega,by omega,by omega,.inr ⟨by omega,p.top⟩⟩) d).reject

theorem Lake.low (s : Bounds a c k m) (p : Lake a c k m i j P) (l:x≤3*a)
    (w:cut a c P x (4*a+k+u)) (t:i<u) (hi:u<m) : ¬goodAt a c off P x := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  by_cases a₁:x=3*a
  · subst x
    have f:Room a c (3*a+1) P:=by
      refine ⟨p.f.toReady,?_⟩
      intro z b h;by_cases z₁:z<3*a
      · exact p.f.haveAt _ b z₁
      rw [show z=3*a by omega];exact p.q0 s
    exact (CoastPass.zero s.toSize s.e f (by omega)).reject
  have :=w.2;unfold D at this
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:2*a+k≤x)
  rw [Nat.add_assoc];exact p.north s (by omega) (by omega)

#print axioms Lake.low

end
end Screen.DuoPass.FanFifth.WideSplit

