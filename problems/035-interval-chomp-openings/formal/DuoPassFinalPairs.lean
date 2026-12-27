import DuoPassFinalLeft
namespace Screen.DuoPass.Final
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

namespace Lane
theorem join (s : Bounds a c k m) (h : Lane a c m P) : Answer a c P (4*a) (6*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  let R:=duo a c P (4*a) (6*a-1)
  have kept (z) (l : 4*a<z) (u : z<5*a) : R z ↔ P z :=
    ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨h.last,by unfold D;omega⟩,?_⟩
  refine FifthHigh.oneLoss (P:=R) s.toSize s.e s.l s.w
    (FifthHigh.one s (FifthHigh.leaves s))
    ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩,?_,?_,?_⟩
    (.inl ((kept _ (by omega) (by omega)).mpr (h.full _ (by omega) (by omega))))
  · intro z p;have :=h.top z p.1.1;have :=p.1.2;have :=p.2;unfold D at *;omega
  · intro z u
    have p (r:R (4*a+z)) : z=1 := by
      have :=r.1.2;unfold D at this
      apply Classical.byContradiction;intro b;exact h.two (by rw [show 4*a+2=4*a+z by omega];exact r.1.1)
    exact ⟨p,fun e=>by subst z; exact (kept _ (by omega) (by omega)).mpr h.x⟩
  rw [popEq (Q:=P) (by intro z l u;exact kept _ (by omega) u),
    Rim.popAdd P (by omega : 4*a+3≤4*a+m) (by omega),popfull (l:=4*a+m)
      (by intro z l u;exact h.full z l (by omega))]
  have :=h.e;omega

theorem b1 (s : Bounds a c k m) (h : Lane a c m P) : Answer a c P (5*a+1) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  let R:=duo a c P (5*a+1) (3*a+2)
  have full (z) (l : 4*a+k+3≤z) (u : z≤5*a) : R z :=
    ⟨⟨h.full _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨h.full _ (by omega) (by omega),⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  refine Stop.loss (P:=R) s ⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩ ?_
    ⟨⟨h.x,by unfold D;omega⟩,by unfold D;omega⟩ ?_ (full _ (by omega) (by omega)) ?_
  · intro j u
    exact ⟨fun p g=>p.2 (by unfold D;omega),fun g=>
      ⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩
  · intro z p;have :=h.top z p.1.1;have :=p.1.2;have :=p.2;unfold D at *;omega
  rw [popfull (by intro z l u;exact full z l (by omega))];omega

theorem clear (s : Bounds a c k m) (h : Lane a c m P) (u : x≤4*a)
    (early : Early a c m) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  by_cases z:x=4*a
  · subst x;exact (h.join s).reject
  by_cases l:x≤3*a
  · exact CoastPass.initial s.toSize s.e h.f (by omega) l
  by_cases b:(3*a<x ∧ x≤3*a+m) ∨ (4*a-m≤x ∧ x<4*a)
  · exact early h x b
  have o:=CoastPass.center s.toSize s.e h.f (by omega) (j:=x-3*a) (by omega) (by omega)
  rw [show 3*a+(x-3*a)=x by omega] at o
  exact o.reject
end Lane
end
end Screen.DuoPass.Final
