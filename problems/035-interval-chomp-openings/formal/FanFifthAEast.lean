import FanFifthAOuter
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

namespace Window
structure East (a c m : Nat) (P : Board) : Prop where
  f : Room a c (4*a+1) P
  x : P (4*a+1)
  two : ¬P (4*a+2)
  full : ∀ z,4*a+(m-1)≤z → z≤5*a+1 → z≠5*a-1 → P z
  empty : ¬P (5*a-1)
  miss : ¬P (4*a+(m-2))
  last : P (6*a-2)
  top : ∀ z,P z → z≤5*a+1 ∨ z=6*a-2
  e : pop P (4*a+3) (4*a+(m-2))%2=0
end Window
namespace Window
variable (s : Bounds a c k m) (h : East a c m P)
include s h

theorem East.count : pop P (4*a+3) (5*a)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e; have :=s.odd
  rw [Rim.popAdd _ (j:=4*a+(m-2)) (by omega) (by omega)]
  have :=Bay.twoHoles (P:=P) (by omega : 4*a+(m-2)≤4*a+(m-2))
      (by omega : 4*a+(m-2)<5*a-1) (by omega : 5*a-1<5*a) (by
        intro z l u
        refine ⟨fun p=>⟨fun w=>h.miss (w ▸ p),fun w=>h.empty (w ▸ p)⟩,
          fun v=>h.full z (by have :=v.1;omega) (by omega) v.2⟩)
  have :=h.e;omega

theorem East.draw : Draw a c k m P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  exact ⟨⟨⟨h.f,fun z p l=>by have :=h.top _ p;omega⟩,h.x,h.two,
    h.full _ (by omega) (by omega) (by omega)⟩,
    .inl (h.full _ (by omega) (by omega) (by omega)),by
      rw [popfull (by intro z l u;exact h.full _ (by omega) (by omega) (by omega))];omega⟩

theorem East.prefix : Middle.left a (m-2) P%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold Middle.left
  rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),popSingle (by omega) (by omega) h.x (by
     intro z l u p
     by_cases b:z=4*a+2
     · subst z;exact False.elim (h.two p)
     omega)]
  have :=h.e;omega

theorem East.point : ¬goodAt a c off P (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have d: Middle.left a (m-1) P%2=1 := by
    unfold Middle.left
    rw [show 4*a+(m-1)=4*a+(m-2)+1 by omega,grow _ (by omega),bit0 h.miss,Nat.add_zero]
    exact h.prefix s
  have e: Middle.tail a k (m-1) P=1 := by
    unfold Middle.tail
    refine popSingle (by omega) (by omega) (h.full (5*a) (by omega) (by omega) (by omega)) ?_
    intro z l u p
    by_cases b:z=5*a-1
    · subst z;exact False.elim (h.empty p)
    omega
  exact (((h.draw s).join s (forkLaw s) (by omega) (by omega) d (by rw [e])).flip (by unfold D;omega)).reject

theorem East.ends : Answer a c P (4*a) (6*a-2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P (4*a) (6*a-2)
  have kept (z) (l : 4*a<z) (u : z<5*a) : R z ↔ P z :=
    ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨h.last,by unfold D;omega⟩,?_⟩
  refine FifthHigh.oneLoss (P:=R) s.toSize s.e s.l s.w
    (FifthHigh.one s (FifthHigh.leaves s))
    ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩,?_,?_,?_⟩
    (.inl ((kept _ (by omega) (by omega)).mpr (h.full _ (by omega) (by omega) (by omega))))
  · intro z p;have :=h.top z p.1.1;have :=p.1.2;have :=p.2;unfold D at *;omega
  · intro z u
    have p (r:R (4*a+z)) : z=1 := by
      have :=r.1.2;unfold D at this
      apply Classical.byContradiction;intro b;exact h.two (by rw [show 4*a+2=4*a+z by omega];exact r.1.1)
    exact ⟨p,fun e=>by subst z; exact (kept _ (by omega) (by omega)).mpr h.x⟩
  rw [popEq (Q:=P) (by intro z l u;exact kept _ (by omega) u)]
  exact h.count s
end Window
end Ends
end
end Screen.DuoPass.FanFifth
