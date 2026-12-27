import CrestPassShearPad
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k m i j x y z u v n t r b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Shear
variable (s : Bounds a c k m) (h : Pad a c k m i j P)
include s h

theorem Pad.clear (l:j<t) (u:t≤m-2)
    (route : (x=t ∧ t%2=0 ∧ y=m) ∨ (x=k+t ∧ y=m) ∨
      (x=t-1 ∧ j<x ∧ t%2=0 ∧ y=k+t)) :
    Answer a c P (3*a+x) (3*a+y):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.il;have :=h.iu
  let R:=duo a c P (3*a+x) (3*a+y)
  have q(z)(w:z≤a):R (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠k+m ∧ z≠x ∧ z≠y:=by
    unfold R;rw [duo_eq,h.q _ w];unfold Gone D;omega
  have cap(z)(p:R z):z≤4*a:=by
    have :=h.top z p.1.1;have u:=p.2;have w:=p.1.2;unfold D at w u;omega
  have ch:Chart a c k m i j R:=⟨h.l,h.u,h.il,h.iu,
    CrestPass.kept s.toSize h.f (by omega) (by omega),(q 0 (by omega)).mpr (by omega),
    (by rw [q _ (by omega)];omega),(q _ (by omega)).mpr (by omega),
    fun z l u=>(q _ (by omega)).mpr (by omega),by rw [show 4*a=3*a+a by omega,q _ (by omega)];omega,cap⟩
  refine ⟨(h.q _ (by omega)).mpr (by omega),⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  let r:=if y=m then m else t-1
  have d:y=m ∧ r=m ∨ y≠m ∧ r=t-1:=by unfold r;split <;> omega
  apply ch.mode s l u (by omega:t-1≤r) (by omega)
  · intro z l u;rw [q _ (by omega)];omega
  · intro z l u;rw [q _ (by omega)];omega
  · intro z l u;apply ch.word s (by omega) (by omega)
    · rw [q _ (by omega)];simp;omega
    rw [q _ (by omega)];simp;omega
  rcases route with ⟨e,o,b⟩|⟨e,b⟩|⟨e,g,o,b⟩
  · left;refine ⟨by omega,?_,.inr ⟨o,?_⟩⟩ <;>
      apply ch.word s (by omega) (by omega) <;> rw [q _ (by omega)] <;> simp <;> omega
  · left;refine ⟨by omega,?_,.inl ?_⟩ <;>
      apply ch.word s (by omega) (by omega) <;> rw [q _ (by omega)] <;> simp <;> omega
  right;refine ⟨by omega,?_,o,?_⟩ <;>
    apply ch.word s (by omega) (by omega) <;> rw [q _ (by omega)] <;> simp <;> omega

theorem Pad.corner (g:i=2) : Answer a c P (4*a-2) (3*a+m):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.il;have :=h.iu
  let R:=duo a c P (4*a-2) (3*a+m)
  have q(z)(w:z≤a):R (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z<k+m-1 ∧ z≠m ∨ z=a:=by
    unfold R;rw [duo_eq,h.q _ w];unfold Gone D;omega
  have cap(z)(p:R z):z≤4*a:=by
    have :=h.top z p.1.1;have u:=p.2;unfold D at u;omega
  have ch:Chart a c k m i j R:=⟨h.l,h.u,h.il,h.iu,
    CrestPass.kept s.toSize h.f (by omega) (by omega),(q 0 (by omega)).mpr (by omega),
    (by rw [q _ (by omega)];omega),(q _ (by omega)).mpr (by omega),
    fun z l u=>(q _ (by omega)).mpr (by omega),by rw [show 4*a=3*a+a by omega,q _ (by omega)];omega,cap⟩
  refine ⟨?_,⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    show Loss a c off R from ch.corner (P:=R) s g (by intro z l u;rw [q _ (by omega)];omega) (by intro z l u;rw [q _ (by omega)];omega)⟩
  rw [show 4*a-2=3*a+(k+m-1) by omega,h.q _ (by omega)];omega

#print axioms Pad.clear
#print axioms Pad.corner

end Shear
end
end Screen.DuoPass.FifthHigh
