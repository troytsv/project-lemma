import CrossForm
import CoastPassFoot
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open Narrow.Shore
variable (s:Bounds a c k n) (h:Form a c k n i j b P)
include s h

theorem Form.foot : Bay.Foot a c k n P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this
  refine ⟨h.f,fun z p=>by have :=h.cap _ p;omega,
    (h.top _ (by omega) (by omega)).mpr (by omega),
    .inl ((h.top _ (by omega) (by omega)).mpr (by omega)),?_,?_⟩
  · by_cases u:i=3
    · exact .inr ((h.top _ (by omega) (by omega)).mpr (by omega))
    exact .inl ((h.top _ (by omega) (by omega)).mpr (by omega))
  rw [Gap.add P (by omega:4*a+1≤4*a+k) (by omega)]
  have p:=Wing.Front.countSlot (P:=P) (x:=4*a+i) (Nat.le_refl _)
    (by omega:4*a+1≤4*a+k) (Nat.le_refl _) (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)
  have q:=Wing.Front.countSlot (P:=P) (x:=4*a+k+j) (Nat.le_refl _)
    (by omega:4*a+k≤5*a+1) (Nat.le_refl _) (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)
  have :=s.odd
  rw [ite_eq_left (by omega)] at p q;omega

theorem Form.easy (w:¬hard n j b) : Answer a c P (4*a+2) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this
  let R:=duo a c P (4*a+2) (4*a+1)
  have up (z) (v:4*a<z) (u:z≤5*a) : R z ↔ 4*a+2<z ∧ z≠4*a+i ∧ z≠4*a+k+j := by
    unfold R duo cut D;rw [h.top z v u];omega
  have g:=h.foot s
  have d : Lower a c R:=by
    refine ⟨CrestPass.kept s.toSize g.room (by omega) (by omega),
      fun z l u=>⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro z p;have :=h.cap z p.1.1;have :=p.2;unfold D at this;omega
  have par (r) (l:3≤r) (u:r≤a+1) : pop R (4*a+2) (4*a+r)+2=pop P (4*a+1) (4*a+r) := by
    rw [Gap.add P (by omega:4*a+1≤4*a+2) (by omega),popSingle (by omega) (by omega) g.one
      (by intro z l u _;omega)]
    have t:=popDrop (Q:=R) (by omega:4*a+2≤4*a+2) (by omega:4*a+2<4*a+r)
      ((h.top _ (by omega) (by omega)).mpr (by omega)) (by intro z l u;rw [up _ (by omega) (by omega),h.top _ (by omega) (by omega)];omega)
    omega
  refine ⟨(h.top _ (by omega) (by omega)).mpr (by omega),⟨g.one,by unfold D;omega⟩,d.aligned s
    ⟨4*a+n+1,by omega,by omega,(up _ (by omega) (by omega)).mpr (by omega)⟩ ?_ ?_⟩
  · have z:=par (a+1) (by omega) (by omega)
    rw [show 4*a+(a+1)=5*a+1 by omega] at z
    unfold R at z; have :=g.parity;omega
  intro t l u
  by_cases v:t=2
  · subst t;left;rw [pop0 (by intros;omega)]
  rw [popEq (P:=R) (Q:=P) (l:=4*a+k+t+1) (r:=5*a+1)
    (by intro z l u;rw [up _ (by omega) (by omega),h.top _ (by omega) (by omega)];omega)]
  have p:=par t (by omega) (by omega)
  have e:=h.prefix s (by omega:1≤t) (by omega)
  have f:=h.suffix s (by omega:1≤t) (by omega)
  unfold R at p
  unfold hard at w
  split at e <;> split at f <;> omega

#print axioms Form.easy
#print axioms Form.foot
end
end Screen.Coast.Cross
