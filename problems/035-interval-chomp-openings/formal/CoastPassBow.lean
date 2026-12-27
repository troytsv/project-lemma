import CoastPassFirstLong
import GapPassFront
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

def Clears (a c k x y:Nat) := ∀ z,5*a+(k+2)≤z → z<6*a-1 → D a c x z ∨ D a c y z

def Move (a c k:Nat) (P:Board) (x:Nat) := ∃ y,Answer a c P x y ∧ Clears a c k x y

structure Bow (a c k n j:Nat) (M:Prop) (P:Board) : Prop where
  f:Room a c (4*a+1) P
  idx:j=n-1 ∨ j=n
  top:∀ z,4*a<z → z≤5*a → (P z ↔ z<5*a ∧ z≠4*a+k+j)
  head:∀ z,5*a<z → z<5*a+(n-2) → P z
  bound:∀ z,P z → z<5*a+(n-2) ∨ z=5*a+(n-1) ∧ M
  last:M → P (5*a+(n-1))

variable (s:Bounds a c k n) (h:Bow a c k n j M P)
include s h

theorem Bow.full (r)(l:1≤r)(u:r≤n): P (4*a+r) :=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  exact (h.top _ (by omega) (by omega)).mpr (by omega)

theorem Bow.foot : Foot a c k n P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  refine ⟨h.f,fun _ p=>by have :=h.bound _ p;omega,h.full s _ (by omega) (by omega),
    .inl (h.full s _ (by omega) (by omega)),.inl (h.full s _ (by omega) (by omega)),?_⟩
  rw [holeCount P (i:=4*a+k+j) (by omega:4*a+1≤5*a) (by omega) (by omega)
    (by intro z l u;exact h.top _ l (by omega))]
  split <;>omega

theorem Bow.first (l:1≤x) (u:x≤n) : ¬goodAt a c off P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  by_cases d:x%2=1
  · refine fun g=>pOdd s h.f (fun _ p=>by have :=h.bound _ p;omega) ?_ l u d g.2
    intro z l u;exact (h.top _ l (by omega)).mpr (by omega)
  by_cases b:x=n
  · apply (Cross.firstReply s h.f (by omega:2≤x) u ?_).reject
    rw [pop0 (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)]
  apply (pArc s h.f (by omega:2≤x) (by omega) (by omega) (fun z l u=>
    (h.top _ l (by omega)).mpr (by omega)) h.idx (fun _ l u=>h.top _ (by omega) u)
    (h.head _ (by omega) (by omega)) ?_).reject
  rw [popfull (fun z l u=>h.head _ (by omega) (by omega))];omega

theorem Bow.lower (l:4*a-n≤x) (u:x≤4*a) : Move a c k P x :=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  exact ⟨_,Bay.high s h.f (h.full s) _ l u,by intro z l u;unfold D;omega⟩

theorem Bow.middle (l:4*a+(n-1)≤x) (u:x≤4*a+k+2) : Move a c k P x :=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  exact ⟨_,((h.foot s).mirror s (by omega) (by omega) ((h.top x (by omega) (by omega)).mpr
    (by omega)) (.inl (h.full s _ (by omega) (by omega)))).flip (by unfold D;omega),
    by intro z l u;unfold D;omega⟩

theorem Bow.start : Move a c k P (4*a+1) :=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  exact ⟨_,(h.foot s).mirror s (by omega) (by omega) (h.full s n (by omega) (by omega))
      (.inl (h.full s _ (by omega) (by omega))),by intro z l u;unfold D;omega⟩

#print axioms Bow.first
#print axioms Bow.lower
#print axioms Bow.middle
#print axioms Bow.start
end Bay
end
end Screen.Coast
