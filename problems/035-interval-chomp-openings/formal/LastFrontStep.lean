import LastFrontPocket
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t x z : Nat} {P : Board}

def bulk (a m j : Nat) (P : Board) :=
  pop P (j+1) (m-2) + pop P (2*m-2) (2*m+2) + (if j=0 then J a P else 0)
def tips (a m i : Nat) (P : Board) := pop P (2*a-m+i) (2*a+i)
def small (a m j x : Nat) := (j<x ∧ x<m-2) ∨
  (2*m-2≤x ∧ x<2*m+2) ∨ (x=a-1 ∧ j=0)
def high (a m i x : Nat) := 2*a-m+i≤x ∧ x<2*a+i

namespace Pocket
variable (e : Edge a c m) (b : Pocket a c m i j h P)
include e b

theorem safeMove (p : P x) (q : ¬wake a (2*m) m (cut a c P x)) :
    small a m j x ∨ high a m i x := by
  have := e.eq; have := b.lt; have := b.le; have := b.bound
  have f := b.board.1 _ p
  unfold coast at f
  rcases b.cap _ p with u|u
  · by_cases l : x<m-2
    · exact .inl (.inl ⟨b.above e l q,l⟩)
    by_cases k : 2*m-2≤x ∧ x<2*m+2
    · exact .inl (.inr (.inl k))
    by_cases v : a≤x
    · exact False.elim (q (b.banW e v u p))
    have t : x=a-1 := by omega
    subst x
    exact .inl (.inr (.inr ⟨rfl,b.banJ e q⟩))
  exact .inr u

theorem step (p : P x) (q : ¬wake a (2*m) m (cut a c P x)) :
    Pocket a c m i j (min x h) (cut a c P x) := by
  have v := b.safeMove e p q
  unfold small high at v
  have := e.eq; have := e.cm; have := e.small
  have := b.lt; have := b.le; have := b.bound
  refine ⟨b.board.cutAt (by omega),b.bound,by omega,by omega,
    fun t _=>⟨b.low t (by omega),by unfold D; omega⟩,?_,
    ⟨b.hit,by unfold D; omega⟩,fun t l y=>b.beforeW t l y.1,?_,q⟩
  · intro y
    by_cases u : x≤h
    · exact y.2 (.inl (by omega))
    apply b.miss
    rw [show h=min x h by omega]
    exact y.1
  intro z w
  rcases b.cap _ w.1 with l|l
  · left
    have := w.2; unfold D at this
    omega
  exact .inr l

theorem upper (v : (2*m-2≤x ∧ x<2*m+2) ∨ high a m i x) :
    ¬wake a (2*m) m (cut a c P x) := by
  unfold high at v
  have := e.eq; have := e.small
  intro w
  apply b.quiet
  obtain ⟨t,l,u,r⟩ := w
  refine ⟨t,l,u,?_⟩
  have eq (z) (d : z<m-2 ∨ a-1≤z ∧ z<a+m-1) : cut a c P x z ↔ P z :=
    and_iff_left (by unfold D;omega)
  rw [ite_eq_left rfl] at r
  rw [ite_eq_left rfl,shallow,lead,J,Wn,
    show bit P (a-1)=bit (cut a c P x) (a-1) by
      unfold bit; rw [propext (eq _ (by omega))],
    show pop P 0 (min t (m-2)) = pop (cut a c P x) 0 (min t (m-2)) from
      popEq (fun z _ _=>(eq z (by omega)).symm),
    show pop P (a+0) (a+t)=pop (cut a c P x) (a+0) (a+t) from
      popEq (fun z _ _=>(eq z (by omega)).symm)]
  exact r

theorem empty (l : 2*m-2≤x) (u : x<2*m+2) :
    tips a m i (cut a c P x)=0 := by
  have := e.eq; have := e.cm; have := e.small; have := b.bound
  exact pop0 (fun y _ _ w=>w.2 (by unfold D; omega))

theorem fullR (t : tips a m i P≠0) (l : 2*m-2≤x) (u : x<2*m+2) : P x := by
  have := e.eq; have := e.cm; have := e.small; have := b.bound
  obtain ⟨z,y,w,p⟩ := popPoint t
  exact b.board.2.2 z p x (.inr ⟨l,.inr (.inl u)⟩) (by unfold D; omega)
end Pocket
end
end EvenG.LastFront
