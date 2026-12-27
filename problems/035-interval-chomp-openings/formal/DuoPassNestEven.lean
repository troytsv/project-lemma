import DuoPassNestDesk
import DuoPassShadeDone
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

namespace Nest

namespace Wave
variable (s:Bounds a c k m) (h:Wave a c k m i P)
include s h


theorem drop : Room a c (3*a) P ∧ hs a P=1 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  refine ⟨⟨h.f.toReady,fun z l u=>h.f.haveAt _ l (by omega)⟩,?_⟩
  refine popSingle (x:=a) (by omega) (by omega) (by rw [CrestPass.hole,show 3*a+a=4*a by omega];exact h.a0) ?_
  intro z l u v;apply Classical.byContradiction;intro b
  exact v (h.f.haveAt _ (by omega) (by omega))

theorem evenH (l:3≤r) (u:r≤m) (e:pop P (4*a+k+3) (4*a+k+r)%2=0)
    (b:pop P (4*a+k+3) (5*a)%2=0) : Answer a c P (3*a+(k+r)) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  let R:=duo a c P (3*a+(k+r)) (4*a+1)
  have p:=h.f.haveAt (3*a+(k+r)) (by omega) (by omega)
  have left (z) (v:4*a+2≤z) (w:z<4*a+k+r) : R z ↔ P z := by
    unfold R;rw [duo_eq,and_iff_left (by unfold Gone D;omega)]
  have q:Shade a c k R:=by
    refine ⟨kept s.toSize (h.drop s).1 (by omega) (by omega),
      fun j u=>⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩
    · intro z v;have :=h.cap _ v.1.1
      have w:z≠4*a:=fun r=>h.a0 (r ▸ v.1.1)
      have :=v.2;unfold D at this;omega
    unfold R duo;rw [FifthHigh.extra (by omega),Dawn.dual s p (by omega) (by omega),(h.drop s).2]
  refine ⟨p,⟨h.head _ (by omega) (by omega),by unfold D;omega⟩,
    q.core s ((left _ (by omega) (by omega)).mpr (h.head _ (by omega) (by omega))) ?_ ?_⟩
  · have d:=h.parity
    rw [Rim.popAdd P (j:=4*a+2) (by omega) (by omega),popfull (r:=4*a+2)
      (by intro z l u;exact h.head _ (by omega) (by omega)),
      Rim.popAdd P (l:=4*a+2) (j:=4*a+k+3) (by omega) (by omega)] at d
    rw [popEq (Q:=P) (by intro z l u;exact left _ l (by omega))];omega
  rw [Rim.popAdd R (j:=4*a+k+r) (by omega) (by omega),
    pop0 (l:=4*a+k+r) (by intro z l u v;exact v.1.2 (by unfold D;omega)),Nat.add_zero,
    popEq (Q:=P) (by intro z l u;exact left _ (by omega) u)]
  exact e

theorem left : ¬goodAt a c off P (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  by_cases b:pop P (4*a+k+3) (5*a)%2=0
  · exact ((h.evenH s (r:=3) (by omega) (by omega)
      (by rw [pop0 (by intros;omega)]) b).flip (by unfold D;omega)).reject
  have fill:=h.fill.resolve_right (fun g=>b g.2)
  let R:=duo a c P (3*a+(i+1)) (4*a+1)
  have p:=h.f.haveAt (3*a+(i+1)) (by omega) (by omega)
  have keep (z) (v:4*a+2≤z) (w:z<4*a+i) : R z := by
    exact ⟨⟨h.head _ (by omega) w,by unfold D;omega⟩,by unfold D;omega⟩
  have cap (z) (w:R z) : z≤4*a ∨ (4*a+2≤z ∧ z<4*a+i) ∨ (4*a+k+i+1<z ∧ z<5*a) := by
    have :=h.cap _ w.1.1;have vv:z≠4*a+i:=fun e=>h.miss (e ▸ w.1.1)
    have :=w.1.2;have :=w.2;unfold D at *;omega
  have d:hs a R%2=0:=by
    unfold R duo;rw [FifthHigh.extra (by omega),Dawn.dual s p (by omega) (by omega),(h.drop s).2]
  have reply:Answer a c P (3*a+(i+1)) (4*a+1):=by
    refine ⟨p,⟨h.head _ (by omega) (by omega),by unfold D;omega⟩,
      bothFree s (pureY s) (P:=R) (kept s.toSize (h.drop s).1 (by omega) (by omega))
      ⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
      (fun _ v=>by have :=cap _ v;omega) ?_ ?_ d
      (fun _ l u=>⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
      ⟨i+1,by omega,by omega,fun z=>z.1.2 (.inl rfl)⟩⟩
    · rw [Rim.popAdd R (j:=4*a+i) (by omega) (by omega),popfull keep,
        pop0 (by intro z l u v;have :=cap _ v;omega)];omega
    rw [Rim.popAdd P (j:=4*a+k+i+2) (by omega) (by omega),
      popfull (r:=4*a+k+i+2) (by intro z l u;exact fill _ (by omega) (by omega))] at b
    rw [Rim.popAdd R (j:=4*a+k+i+2) (by omega) (by omega),
      pop0 (by intro z l u v;have :=cap _ v;omega),
      popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    omega
  exact (reply.flip (by unfold D;omega)).reject
end Wave
#print axioms Wave.left
end Nest
end
end Screen.DuoPass.Film
