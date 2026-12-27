import EdgeFifthLineD
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Line.n (s : Bounds a c k m) (p : Line a c k m u P) (l : 1≤j) (v : j≤u) :
    ¬goodAt a c off P (2*a+(k+j)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  apply check s p (by omega) (by omega) (by unfold D;omega)
  intro r b eq len R
  have d (z) (h : z<a) : R (2*a+z) ↔ z≠k+j := p.slot s (k+j) (by omega) z h
  have q (z) (h : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z<k+j := by
    have t:=p.qslot s (k+j) (by omega) z h
    exact t.trans (and_congr_right fun _=>by omega)
  have slots : outside m (Profile.slot a R) r 3=7 := by
    apply fullRun _ (.inl rfl)
    intro i l u
    simp only [Profile.slot,Profile.both,Slot.mk.injEq,onB]
    exact ⟨(q _ (by omega)).mpr ⟨p.center _ (by omega) (by omega),by omega⟩,(d _ (by omega)).mpr (by omega)⟩
  have tp : Profile.tip a R=right := by
    simp only [Profile.tip,right,Tip.mk.injEq,onB,offB]
    exact ⟨(d 0 (by omega)).mpr (by omega),(q 0 (by omega)).mpr ⟨p.q0,by omega⟩,
      fun e=>e.2 (by unfold D;omega)⟩
  have mark (z) (h : 1≤z) (b : z≤m) :
      joint a k R z=⟨ink P (3*a+z),true,decide (z<j),decide (z≠j)⟩ := by
    simp only [joint,Joint.mk.injEq,onB]
    rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨Bool.eq_iff_iff.mpr ?_,(d _ (by omega)).mpr (by omega),Bool.eq_iff_iff.mpr ?_,
      Bool.eq_iff_iff.mpr ?_⟩
    · rw [onB,onB,q _ (by omega),and_iff_left (by omega : z<k+j)]
    · rw [onB,decide_eq_true_eq,q _ (by omega)]
      exact ⟨fun e=>by have :=e.2;omega,fun e=>⟨p.center _ (by omega) (by omega),by omega⟩⟩
    rw [onB,decide_eq_true_eq,d _ (by omega)];omega
  rw [tp,slots]
  apply Solo.nRead b j l (by omega)
  · constructor <;> rw [mark _ (by omega) (by omega),onB.mpr (p.center _ (by omega) (by omega))] <;>
      simp [first,show ¬3+2*b+3<j by omega,show ¬3+2*b+2<j by omega,
        show 3+2*b+3≠j by omega,show 3+2*b+2≠j by omega]
  · intro z h t
    rw [mark _ (by omega) (by omega)]
    rw [show decide (z<j)=false by simp [show ¬z<j by omega],decide_eq_true (by omega : z≠j)]
    cases ink P (3*a+z) <;> decide
  · rw [mark _ (by omega) (by omega)];simp only [Nat.lt_irrefl,ne_eq,not_true_eq_false,decide_false]
    cases ink P (3*a+j) <;> decide
  · intro z h t
    rw [mark _ (by omega) (by omega)]
    rw [decide_eq_true t,decide_eq_true (by omega : z≠j)]
    cases ink P (3*a+z) <;> decide
  · rw [mark _ (by omega) (by omega),offB.mpr p.q1]
    constructor
    · rintro rfl;rfl
    intro h;simp [behindH,h,show 1≠j by omega]
  rw [mark _ (by omega) (by omega),onB.mpr p.q2]
  refine ⟨?_,?_,?_⟩
  · rintro rfl;rfl
  · rintro rfl;rfl
  intro h;simp [solid,h,show 2≠j by omega]
#print axioms Line.n
end
end Screen.DuoPass.EdgeFifth.Solo
