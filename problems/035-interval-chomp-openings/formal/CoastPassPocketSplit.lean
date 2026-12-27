import CoastPassPocketA
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass
variable (s : Bounds a c k n) (h : Pocket a c k n i j r P)
include s h

theorem Pocket.split (l:i<x) (u:x≤n-2) (e:x%2=0) :
    Answer a c P (3*a+x) (4*a-2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  let T:=duo a c P (3*a+x) (4*a-2)
  have p:=h.f.haveAt (3*a+x) (by omega) (by omega)
  have q:=h.f.haveAt (4*a-2) (by omega) (by omega)
  have eq (z) (v:z≤a) : T (3*a+z) ↔ z≠x ∧ z≠k+n-1 := by
    unfold T duo cut D;rw [and_iff_right (h.f.haveAt (3*a+z) (by omega) (by omega))];omega
  have top (z) (l:4*a<z) (u:z≤5*a) : T z ↔
      (z<4*a+x ∧ z≠4*a+i) ∨ (4*a+k+x<z ∧ z<4*a+k+(n-1)) := by
    unfold T duo cut D;rw [h.top _ l u];omega
  have cap (z) (v:T z) : z≤4*a ∨ (4*a<z ∧ z<4*a+x) ∨ (4*a+k+x<z ∧ z<4*a+k+n) := by
    by_cases m:4*a<z ∧ z≤5*a
    · have :=(top z m.1 m.2).mp v;omega
    have :=h.cap _ v.1.1;have :=v.2;unfold D at this;omega
  refine ⟨p,⟨q,by unfold D;omega⟩,Beach.Split.loss (P:=T) (i:=x) s
    ⟨CrestPass.kept s.toSize (h.foot s).room (by omega) (by omega),by omega,
      (eq 0 (by omega)).mpr (by omega),(eq 1 (by omega)).mpr (by omega),(eq 2 (by omega)).mpr (by omega),
      fun _ l u=>(eq _ (by omega)).mpr (by omega),?_,cap,
      Narrow.two (by omega) (by omega) (by omega) (by omega) p q (by omega) ?_ c,?_,?_⟩⟩
  · rw [show 4*a=3*a+a by omega,eq _ (by omega),eq _ (by omega)];omega
  · unfold Narrow.even;rw [pop0 (by intro z l u d;exact d (h.f.haveAt _ (by omega) (by omega)))]
  · rw [holeCount (P:=T) (i:=4*a+i) (by omega:4*a+1≤4*a+x) (by omega) (by omega)
      (by intro z l u;rw [top _ (by omega) (by omega)];omega)]
    split <;>omega
  rw [Tandem.stripCount T (by omega:4*a+k+1≤4*a+k+x+1) (by omega:4*a+k+x+1≤4*a+k+(n-1)) (by omega)]
  · omega
  intro z l u;rw [top _ (by omega) (by omega)];omega
#print axioms Pocket.split
end Bay
end
end Screen.Coast
