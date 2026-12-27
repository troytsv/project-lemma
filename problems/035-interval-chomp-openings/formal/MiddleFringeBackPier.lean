import MiddleFringeBackBare

namespace Screen.Coast.Back
open Interval Current.Wide.Arch Screen.DuoPass Screen.DuoPass.FanFifth
noncomputable section
variable {a c k m x y z i j t v : Nat} {P Q : Board}
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.DuoPass.EdgeFifth.Solo


open FifthHigh
structure Pier (a c k m i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  par : i=2 ∧ j=k+(m-1)
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠k+m)
  cap : ∀ z,P z → 4*a<z → 4*a+k+4≤z ∧ z<4*a+k+(m-1)
  ev : ys a k P%2=0

theorem Pier.dark (s : Bounds a c k m) (g : Pier a c k m 2 j P) :
    Answer a c P (3*a+3) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have p:=g.par
  let R:=Interval.duo a c P (3*a+3) (4*a)
  have q (z) (l:z≤a) : R (3*a+z) ↔ z≠1 ∧ z≠2 ∧ z≠3 ∧ z<k+(m-1) := by
    unfold R Interval.duo cut D;rw [g.q _ l];omega
  refine ⟨(g.q _ (by omega)).mpr (by omega),⟨by rw [show 4*a=3*a+a by omega,g.q _ (by omega)];omega,
    by unfold D;omega⟩,FifthHigh.dark s (closeBoth s).1 (P:=R) ?_ (by unfold Night;rw [q _ (by omega)];omega)⟩
  refine ⟨CrestPass.kept s.toSize g.f (by omega) (by omega),(q 0 (by omega)).mpr (by omega),
    by rw [q _ (by omega)];omega,by rw [q _ (by omega)];omega,
    fun i l u=>(q _ (by omega)).mpr (by omega),?_,?_,?_⟩
  · intro z t l;have v:=g.cap _ t.1.1 (by have :=t.2;unfold D at this;omega);omega
  · unfold hs
    rw [Rim.popAdd _ (j:=k+(m-1)) (by omega) (by omega),
      threePop (by omega : 1≤1) (by omega) (by omega : 1≤2) (by omega) (by omega)
        (by omega : 1≤3) (by omega) (by omega) (by omega)
        (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega),
      popfull (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega)]
    omega
  unfold ys
  rw [popEq (Q:=P) (by
    intro z l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp
    intro q;have :=g.cap _ q (by omega);unfold Gone D;omega)]
  exact g.ev

theorem Pier.high (s : Bounds a c k m) (g : Pier a c k m i j P)
    (p : P x) (b : 3*a<x) (u : x<4*a) (q : cut a c P x y) (d : 4*a<y) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨l,h⟩:=g.cap _ q.1 d
  have e:=q.2;unfold D at e
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have :=(g.q z (by omega)).mp p
  have par:=g.par
  by_cases ez:i=2 ∧ z=3
  · obtain ⟨rfl,rfl⟩:=ez;exact (g.dark s).reject
  let R:=Interval.duo a c P (3*a+z) (3*a+(m+1))
  have du : 4≤z ∧ z<m-2 ∨ k+5≤z ∧ z<k+(m-1) := by omega
  clear l h e ez
  have h : Plain a c k m z i j R := by
    refine ⟨CrestPass.kept s.toSize g.f (by omega) (by omega),?_,g.par,.inr du,?_⟩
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

theorem Pier.top (s : Bounds a c k m) (g : Pier a c k m i j P) :
    Answer a c P (4*a) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have p:=g.par
  let R:=Interval.duo a c P (4*a) (3*a+(m+1))
  have q (z) (l:z≤a) : R (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠m+1 ∧ z<k+m := by
    unfold R Interval.duo cut D;rw [g.q _ l];omega
  refine ⟨by rw [show 4*a=3*a+a by omega,g.q _ (by omega)];omega,
    ⟨(g.q (m+1) (by omega)).mpr (by omega),by unfold D;omega⟩,
    Narrow.bareAny s (P:=R) (CrestPass.kept s.toSize g.f (by omega) (by omega)) ((q 0 (by omega)).mpr (by omega))
      ?_ (.inr ?_) ?_ ⟨m+2,by omega,by omega,(q _ (by omega)).mpr (by omega)⟩⟩
  · intro z r;apply Nat.le_of_not_gt;intro h
    have :=g.cap _ r.1.1 h;exact r.2 (by unfold D;omega)
  · rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k m,q _ (by omega),q _ (by omega)];omega
  rw [Rim.popAdd _ (j:=k+m) (by omega) (by omega),Rim.popAdd _ (j:=2) (by omega) (by omega),
    threePop (by omega : 2≤i) (by omega : i<k+m) (by omega : 2≤j) (by omega) (by omega)
      (by omega : 2≤m+1) (by omega) (by omega) (by omega)
      (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega),
    popfull (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega),
    popfull (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega)]
  omega
#print axioms Pier.high
#print axioms Pier.top

end
end Screen.Coast.Back
