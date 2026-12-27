import DLVerdict
import WBayCore
import CPins
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

open Delta

structure Size (a p n g : Nat) : Prop where
  low : 4≤p
  wide : 4*p+14≤a
  left : n+3*p+4=a
  right : g=n+p+1
  ae : a%2=0
  pe : p%2=0

def row (p n x : Nat) := p+3≤x ∧ x<p+n
def arena (a p n g x : Nat) :=
  (p≤x ∧ x<p+n) ∨ (a-3≤x ∧ x<2*a+p+g-2 ∧ x≠2*a-p-5)
def small (a p n : Nat) (x y : Nat) :=
  D a (p+4) x y ∧ (row p n x → 2*a≤y → 2*a+x≤y)
def both (a p u : Nat) :=
  duo a (p+4) (EvenCut.freeGame a (p+4)) u (2*a-p-5)

structure Whole (a p n g : Nat) (P : Pos) : Prop where
  all : ∀ x, x<p → P x
  inside : ∀ x, P x → x<p ∨ arena a p n g x
  closed : ∀ x y, arena a p n g x → P y → D a (p+4) x y → P x

variable (s : Size a p n g)
include s in
theorem board (u₁ : 2*a+p≤u+3) (u₂ : u+2≤2*a+p) (x : Nat) :
    both a p u x ↔ (x<p ∨ arena a p n g x) ∧ x≠u := by
  have := s.low;have := s.wide;have := s.left;have := s.right
  unfold both duo cut EvenCut.freeGame hole D arena; omega

include s in
theorem covered (u₁ : 2*a+p≤u+3) (u₂ : u+2≤2*a+p) :
    Whole a p n g (both a p u) := by
  have := s.low;have := s.wide;have := s.left;have := s.right
  refine ⟨fun x l=>(board s u₁ u₂ x).mpr ⟨.inl l,by omega⟩,
          fun x h=>((board s u₁ u₂ x).mp h).1,?_⟩
  intro x y r k d
  apply (board s u₁ u₂ x).mpr
  exact ⟨.inr r,fun e=>k.1.2 (e ▸ d)⟩

include s in
theorem Whole.step (h : Whole a p n g P) (r : arena a p n g x) :
    Whole a p n g (cut a (p+4) P x) := by
  have := s.low;have := s.wide
  refine ⟨?_,fun _ t=>h.inside _ t.1,?_⟩
  · intro i u
    exact ⟨h.all _ u,by unfold arena at r;unfold D;omega⟩
  intro i j q t d
  exact ⟨h.closed _ _ q t.1 d,fun z=>t.2 (by unfold D at z d ⊢;omega)⟩

include s in
theorem Whole.after (h : Whole a p n g P) (r : x<p) : Narrow a p (cut a (p+4) P x) := by
  have := s.low;have := s.wide;have := s.left;have := s.right
  refine ⟨s.low,s.wide,s.ae,s.pe,?_,?_,x,r,fun q=>q.2 (.inl rfl)⟩
  · intro z u
    have b := h.inside _ u.1
    have k := u.2
    unfold arena at b;unfold D at k;unfold Delta.strip Fan.upper;omega
  intro i j q t d
  refine ⟨?_,fun z=>t.2 (by unfold D at z d ⊢;omega)⟩
  by_cases u : i<p
  · exact h.all _ u
  refine h.closed i j ?_ t.1 d
  unfold Delta.strip Fan.upper at q
  unfold arena;omega
#print axioms Whole.after
end
end Current.Wide.Bay

