import CoastPassBowPair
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

theorem Bow.edge (l:4*a+k+(n-1)≤x) (u:x<5*a) (p:P x) (live:M) : Move a c k P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  have g:=(h.top _ (by omega) (by omega)).mp p
  let R:=duo a c P x (4*a+(n+1))
  have top(z)(l:4*a<z)(u:z≤5*a):R z ↔ z<5*a-2 ∧ z≠4*a+(n+1):=by
    unfold R duo cut D;rw [h.top z l u];omega
  have full(t)(l:1≤t)(u:t≤n):R (4*a+t):=(top _ (by omega) (by omega)).mpr (by omega)
  have b:¬R (5*a):=by rw [top _ (by omega) (by omega)];omega
  have ub(z)(p:R z):z≤5*a+(n-1):=by have :=h.bound _ p.1.1;omega
  refine ⟨_,⟨p,⟨(h.top _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,Long.loss (P:=R) s
    ⟨⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
        fun z l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩,
      fun _ p=>by have :=ub _ p;omega,full _ (by omega) (by omega),
      .inl (full _ (by omega) (by omega)),.inl (full _ (by omega) (by omega)),?_⟩,
      full,(top _ (by omega) (by omega)).mpr (by omega),?_,fun p=>False.elim (b p),
      ?_,fun p=>False.elim (b p)⟩⟩,by intro z l u;unfold D;omega⟩
  · rw [holeCount R (i:=4*a+(n+1)) (by omega:4*a+1≤5*a-2) (by omega) (by omega)
        (by intro z l u;exact top z l (by omega))]
    split <;> omega
  · intro t l u e
    rw [Tandem.stripCount R (Nat.le_refl _) (by omega:4*a+k+t+1≤5*a-2) (by omega)]
    · omega
    intro z l u;rw [top _ (by omega) (by omega)];omega
  refine iff_of_true ?_ b
  rw [holeCount R (i:=5*a+(n-2)) (by omega:5*a+1≤5*a+n) (by omega) (by omega) ?_]
  · split <;>omega
  intro z l u
  refine ⟨fun p=>by have :=h.bound _ p.1.1;omega,?_⟩
  intro d
  have q:P z:=by
    by_cases t:z<5*a+(n-2)
    · exact h.head _ l t
    rw [show z=5*a+(n-1) by omega];exact h.last live
  exact ⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩

theorem Bow.B (l:5*a≤x) (p:P x) (u:x≠5*a+(n-1)) : Move a c k P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  have q:5*a<x ∧ x<5*a+(n-2) := by
    have :=h.bound _ p
    have d:x≠5*a := by
      intro e;subst x;rw [h.top _ (by omega) (by omega)] at p;omega
    omega
  let R:=duo a c P x (3*a+(n-2))
  refine ⟨_,⟨p,⟨h.f.haveAt (3*a+(n-2)) (by omega) (by omega),by unfold D;omega⟩,
    Wing.BPos.Path.loss (P:=R) (i:=n-2) (j:=j) s
      ⟨CrestPass.kept s.toSize (h.foot s).room (by omega) (by omega),by omega,?_,?_,
       (fun z p=>by have :=p.2;unfold D at this;omega),?_⟩⟩,by intro z l u;unfold D;omega⟩
  · intro z v;unfold R duo cut D;rw [and_iff_right (h.f.haveAt (3*a+z) (by omega) (by omega))];omega
  · intro z v w;unfold R duo cut D
    by_cases b:z=4*a
    · rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];omega
    rw [h.top _ (by omega) (by omega)];omega
  rw [holeCount (P:=R) (i:=x) (by omega:5*a+1≤5*a+(n-2)) (by omega) (by omega) (by
    intro z l u;unfold R duo cut D;rw [and_iff_right (h.head z l u)];omega)]
  split <;>omega
#print axioms Bow.edge
#print axioms Bow.B
end Bay
end
end Screen.Coast
