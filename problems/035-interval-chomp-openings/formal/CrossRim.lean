import CrossShore
import CoastPassPGuard
import ZeroPassMatched
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open Screen.DuoPass Screen.DuoPass.FifthHigh
structure RimRow (a c k n i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  l : 2≤i
  u : i≤n
  q : ∀ t,t≤a → (P (3*a+t) ↔ t≠1 ∧ t≠i)
  top : ∀ z,P z → z≤4*a ∨ 4*a+k+i<z ∧ z≤5*a
  e : pop P (4*a+k+i+1) (5*a+1)%2=0

theorem RimRow.core (s:Bounds a c k n) (h:RimRow a c k n i P) :
    Y.Core a c n i (GapPass.short a P) := by
  have :=s.sum;have :=s.offset;have :=h.u;have :=s.w;have :=s.l
  refine ⟨GapPass.shorten h.f,h.l,h.u,?_,⟨?_,by omega⟩,fun _ p=>p.2⟩
  · intro j u;unfold GapPass.short;rw [h.q _ (by omega)];omega
  rw [show 4*a=3*a+a by omega,h.q _ (by omega)];omega

theorem RimRow.plain (s:Bounds a c k n) (h:RimRow a c k n i P) (b : ¬P (5*a)) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=h.u;have :=s.w;have :=s.l
  let T : Board:=fun z=>P z ∧ 4*a+k+i<z ∧ z<5*a
  have eq:P=augment (GapPass.short a P) T:=by
    funext z;apply propext
    refine ⟨fun x=>?_,fun t=>t.elim (fun u=>u.1) (fun u=>u.1)⟩
    rcases h.top z x with w|w
    · exact .inl ⟨x,w⟩
    have ne:z≠5*a:=fun d=>b (d ▸ x)
    exact .inr ⟨x,by omega⟩
  rw [eq]
  refine Y.rise s (h.core s) (fun _ p=>p.2) ?_
  have g:=h.e
  rw [grow _ (by omega),bit0 b,Nat.add_zero] at g
  rw [popEq (Q:=P) (by intro z l u;exact and_iff_left (by omega))];exact g

theorem RimRow.exchange (s:Bounds a c k n) (h:RimRow a c k n i P)
    (b : P (5*a)) (l : 4*a<x) (r : x<5*a) (p:P x) : Answer a c P x (5*a) := by
  have :=s.sum;have :=s.offset;have :=h.u;have :=s.w;have :=s.l
  have :=h.top _ p
  refine ⟨p,⟨b,by unfold D;omega⟩,RimRow.plain (i:=i) s
    ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),h.l,h.u,?_,fun _ v=>h.top _ v.1.1,?_⟩
    (fun v=>v.2 (.inl rfl))⟩
  · intro z u;unfold duo cut D;rw [h.q _ u];omega
  have d:=popDrop (Q:=cut a c P x) (show 4*a+k+i+1≤x by omega) (show x<5*a+1 by omega) p
    (fun _ _ _=>and_congr_right fun _=>by unfold D;omega)
  have v:=popDrop (Q:=duo a c P x (5*a)) (show 4*a+k+i+1≤5*a by omega) (show 5*a<5*a+1 by omega)
    (show cut a c P x (5*a) from ⟨b,by unfold D;omega⟩)
    (fun _ _ _=>and_congr_right fun _=>by unfold D;omega)
  have :=h.e;omega

#print axioms RimRow.exchange

end
end Screen.Coast.Cross
