import Antichain
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

/-- An eraser outside the tested interval makes the two row parities
    sufficient even if the lower guard is active in some descendants. -/
structure SingleSide (a c r m e : Nat) (P : Board) : Prop extends Field a c r P where
  before : e<edge r m
  cover : ∀ j, j<a → T a P j → e≤j ∧ j<r+e

variable {e : Nat}
theorem SingleSide.keep (h : SingleSide a c r m e P) (x) :
    SingleSide a c r m e (cut a c P x) :=
  ⟨h.stay _,h.before,fun j k t => h.cover j k t.1⟩

theorem Veil.unmatched (s : Veil a c r m J) (h : SingleSide a c r m e P)
    (n : bot a P%2=1) : ¬Loss a c J P := by
  intro w
  by_cases b : Layers.bottom a P
  · have := ((s.bottom b).mp w).1
    omega
  have p : P e := by
    apply Classical.byContradiction; intro k
    apply b; intro y t
    have l := h.bound _ t
    apply Nat.lt_of_not_ge; intro u
    obtain ⟨j,rfl⟩ : ∃ j,y=a+j := ⟨y-a,by omega⟩
    have v := h.cover j (by omega) t
    exact k (h.force _ (by omega) t _ v.1 (by omega))
  have := h.before; have := s.coord
  have f : Layers.bottom a (cut a c P e) := by
    intro y t; have := h.bound _ t.1
    apply Nat.lt_of_not_ge; intro u
    obtain ⟨j,rfl⟩ : ∃ j,y=a+j := ⟨y-a,by omega⟩
    have v := h.cover j (by omega) t.1
    exact t.2 ((s.compare (by omega) (by omega)).mpr ⟨v.1,by omega⟩)
  have := bd (show e<a by omega) p c
  obtain ⟨k,z⟩ := recursion.mp w
  exact z ⟨e,p,(s.bottom f).mpr ⟨by omega,fun d => k ((s.fixed (.inl h.before)).mp d)⟩⟩

theorem Veil.side (s : Veil a c r m J) (h : SingleSide a c r m e P) :
    Loss a c J P ↔ bot a P%2=0 ∧ totalB a P%2=0 ∧ ¬J P := by
  induction k : totalB a P using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step (i) (l : i<a) (p : T a P i) :
        Loss a c J (cut a c P (a+i)) ↔
          bot a P%2=0 ∧ totalB a (cut a c P (a+i))%2=0 ∧ ¬J P := by
      have := cutCount i c l p
      rw [ih _ (by omega) (h.keep (a+i)) rfl,intact,s.fixed (.inr (by omega))]
    constructor
    · intro u
      have ev : bot a P%2=0 := by
        apply Classical.byContradiction; intro n
        exact s.unmatched h (by omega) u
      obtain ⟨b,f⟩ := recursion.mp u
      refine ⟨ev,?_,b⟩
      apply Classical.byContradiction; intro t
      obtain ⟨i,_,l,p⟩ := popPoint (show totalB a P≠0 by omega)
      have := cutCount i c l p
      exact f ⟨_,p,(step i l p).mpr ⟨ev,by omega,b⟩⟩
    rintro ⟨v,t,z⟩
    refine recursion.mpr ⟨z,?_⟩
    rintro ⟨x,p,u⟩
    by_cases l : x<a
    · have := bd l p c
      exact s.unmatched (h.keep x) (by omega) u
    have := h.bound x p
    obtain ⟨i,rfl⟩ : ∃ i,x=a+i := ⟨x-a,by omega⟩
    have i1 : i<a := by omega
    have := cutCount i c i1 (show T a P i from p)
    have := ((step i i1 p).mp u).2.1
    omega

end
end Layers
