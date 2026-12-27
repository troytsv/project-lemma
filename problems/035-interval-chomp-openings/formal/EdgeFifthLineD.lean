import EdgeFifthLine
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Line.d (s : Bounds a c k m) (p : Line a c k m u P) (l : 1≤j) (v : j<m) :
    ¬goodAt a c off P (2*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  apply check s p (by omega) (by omega) (by unfold D;omega)
  intro r b eq len R
  have d (z) (h : z<a) : R (2*a+z) ↔ z≠j := p.slot s j (by omega) z h
  have q (z) (h : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ (z<j ∨ j+k<z) :=
    p.qslot s j (by omega) z h
  have slots : outside m (Profile.slot a R) r 3=6 := by
    apply normal
    intro i l u
    rw [slotLit,q _ (by omega),d _ (by omega)]
    exact ⟨fun e=>by have :=e.2;omega,by omega⟩
  have tp : Profile.tip a R=⟨true,true,true⟩ := by
    simp only [Profile.tip,Tip.mk.injEq,onB]
    exact ⟨(d 0 (by omega)).mpr (by omega),(q 0 (by omega)).mpr ⟨p.q0,by omega⟩,p.top,by unfold D;omega⟩
  have fixed (z) (h : 1≤z) (b : z≤m) (t : j<z) :
      joint a k R z=⟨false,true,ink P (3*a+(k+z)),true⟩ := by
    simp only [joint,Joint.mk.injEq,onB,offB]
    rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨fun e=>by have :=((q _ (by omega)).mp e).2;omega,
      (d _ (by omega)).mpr (by omega),Bool.eq_iff_iff.mpr ?_,(d _ (by omega)).mpr (by omega)⟩
    rw [onB,onB,q _ (by omega),and_iff_left (by omega : k+z<j ∨ j+k<k+z)]
  have free (z) (h : 1≤z) (t : z<j) : joint a k R z=⟨ink P (3*a+z),true,false,true⟩ := by
    simp only [joint,Joint.mk.injEq,onB,offB]
    rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨Bool.eq_iff_iff.mpr ?_,(d _ (by omega)).mpr (by omega),
      fun e=>by have :=((q _ (by omega)).mp e).2;omega,(d _ (by omega)).mpr (by omega)⟩
    rw [onB,onB,q _ (by omega),and_iff_left (by omega : z<j ∨ j+k<z)]
  rw [tp,slots]
  refine dRead b j l (by omega) ?_ ?_ ?_ ?_ ?_
  · intro z h t
    rw [fixed z (by omega) (by omega) h]
    by_cases a : P (3*a+(k+z))
    · rw [onB.mpr a]
      exact .inr ⟨Nat.le_of_not_gt fun v=>p.gap z (by omega) (by omega) a,rfl⟩
    rw [offB.mpr a];exact .inl rfl
  · simp only [joint,dropD,Joint.mk.injEq,offB,onB]
    rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    exact ⟨fun e=>by have :=((q _ (by omega)).mp e).2;omega,
      fun e=>(d _ (by omega)).mp e rfl,
      fun e=>by have :=((q _ (by omega)).mp e).2;omega,(d _ (by omega)).mpr (by omega)⟩
  · intro z h t;rw [free z h t];cases ink P (3*a+z) <;> decide
  · intro h;rw [free 1 (by omega) h,offB.mpr p.q1];rfl
  constructor
  · intro h;rw [fixed 2 (by omega) (by omega) (by omega),onB.mpr (p.center _ (by omega) (by omega))];rfl
  intro h;rw [free 2 (by omega) h,onB.mpr p.q2];rfl
#print axioms Line.d
end
end Screen.DuoPass.EdgeFifth.Solo
