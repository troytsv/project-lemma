import CoastPassBow
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass
open Wing
variable {M:Prop}
variable (s:Bounds a c k n) (h:Bow a c k n j M P)
include s h

theorem Bow.reach (l:3≤i) (u:i<n-2) (e:i%2=1) (d:j=n-1) :
    Move a c k P (4*a+i) :=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  let T:=duo a c P (4*a+i) (3*a+(n-1))
  have cap(z)(q:T z):z<5*a+i:=by
    have :=h.bound _ q.1.1;have :=q.1.2;unfold D at this;omega
  refine ⟨_,⟨h.full s i (by omega) (by omega),⟨h.f.haveAt (3*a+(n-1)) (by omega) (by omega),by unfold D;omega⟩,
    Wing.BPos.Arc.loss (P:=T) (i:=i) s
      (CrestPass.kept s.toSize (h.foot s).room (by omega) (by omega)) (by omega) (by omega)
      ?_ ?_ cap ?_⟩,by intro z l u;unfold D;omega⟩
  · intro z u;unfold T duo cut D;rw [and_iff_right (h.f.haveAt (3*a+z) (by omega) (by omega))];omega
  · intro z l u;unfold T duo cut D
    by_cases b:z=4*a
    · rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];omega
    rw [h.top z (by omega) u];omega
  rw [popfull (by intro z l u;exact ⟨⟨h.head z l (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
  omega

theorem Bow.matchPair (l:2≤i) (u:i≤n-2)
    (g:(i%2=0 ∧ ((j=n-1 ∧ r=k+2) ∨ (j=n ∧ r=n+1) ∨
        (j=n-1 ∧ i=n-2 ∧ k+3≤r ∧ r≤k+i))) ∨
        (i%2=1 ∧ j=n ∧ k+i≤r ∧ r≤k+i+1)) :
    Move a c k P (4*a+i) ∧ Move a c k P (4*a+r) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  have full:=h.full s i (by omega) (by omega)
  have high:P (4*a+r):=(h.top _ (by omega) (by omega)).mpr (by omega)
  let T:=duo a c P (4*a+i) (4*a+r)
  have a' : Answer a c P (4*a+i) (4*a+r) := by
    refine ⟨full,⟨high,by unfold D;omega⟩,Pocket.loss (P:=T) (i:=i) (j:=j) (r:=r) s
      ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
        fun z l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩,
      by omega,by omega,?_,?_,?_,?_⟩ (by omega)⟩
    · intro z l u;unfold T duo cut D;rw [h.top z l u];omega
    · intro z q;have :=h.bound _ q.1.1;have :=q.1.2;unfold D at this;omega
    · intro _ z l u;exact ⟨⟨h.head z l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    intro o
    rw [popfull (by intro z l u;exact ⟨⟨h.head z l (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
    omega
  have hit:Clears a c k (4*a+i) (4*a+r):=by intro z l u;unfold D;omega
  exact ⟨⟨_,a',hit⟩,⟨_,a'.flip (by unfold D;omega),fun z l u=>(hit _ l u).symm⟩⟩

#print axioms Bow.reach
#print axioms Bow.matchPair
end Bay
end
end Screen.Coast
