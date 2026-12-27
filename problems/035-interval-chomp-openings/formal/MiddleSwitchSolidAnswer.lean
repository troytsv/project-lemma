import MiddleSwitchSolidShape
namespace Screen.Coast.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile
open Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y t m s b d : Nat} {P : Board} {f : Nat → Joint}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

open Narrow
variable (h : Bounds a c k n) (g : Field a c k n j x y P)
include h g

theorem Field.lowAnswer (l : 2≤i) (u : i<j) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=h.sum;have :=h.offset;have :=h.l;have :=h.w
  have :=g.small;have :=g.large;have :=g.shape
  refine ⟨(g.row _ (by omega)).mpr (by omega),⟨(g.row _ (by omega)).mpr (by omega),
    by unfold D;omega⟩,?_⟩
  refine shearBare h g.small g.large l u (CrestPass.kept h.toSize g.f (by omega) (by omega))
    ?_ ?_ g.shape
  · intro z p
    have :=g.cap _ p.1.1
    have w:=p.2;unfold D at w;omega
  intro r t
  unfold duo cut D
  rw [g.row _ t]
  omega

theorem Field.highAnswer (l : 3*a+j≤t) (u : t<4*a) (p : P t) :
    Answer a c P t (4*a) := by
  have :=h.sum;have :=h.offset;have :=h.l;have :=h.w
  have :=g.small;have :=g.large;have :=g.shape
  have q : P (4*a) := by rw [show 4*a=3*a+a by omega];exact (g.row _ (by omega)).mpr (by omega)
  have z : P (3*a) := (g.row 0 (by omega)).mpr (by omega)
  refine ⟨p,⟨q,by unfold D;omega⟩,?_⟩
  refine xMatch h (CrestPass.kept h.toSize g.f (by omega) (by omega))
    ⟨⟨z,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨(g.row _ (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    (iff_of_false (fun x=>x.2 (.inl rfl)) ?_) (fun z r=>by have :=g.cap _ r.1.1;omega)
    ?_ (two (by omega) (by omega) (by omega) (by omega) p q (by omega) (g.evenQ h) c) ?_
  · intro v
    have r:=v.1.1
    rw [Nat.add_assoc,g.row _ (by omega)] at r
    exact r.2.1 rfl
  · rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),
        pop0 (l:=4*a+j) (by intro z u _ p; have:=g.cap _ p.1.1;omega),Nat.add_zero,popEq (Q:=P)]
    · exact g.ev
    intro z v w
    exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  apply maxTwo (i:=x) (j:=t-3*a)
  intro v d r
  unfold CrestPass.hole duo cut D
  rw [g.row _ (by omega)]
  omega

#print axioms Field.lowAnswer
#print axioms Field.highAnswer
end
end Screen.Coast.Shear

