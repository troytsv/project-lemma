import FanPass
import SplitWin
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}

def enc (a c x : Nat) := if x<2*a+1-c then x+a else x+a-1
def image (a c : Nat) (P : Board) : Board := fun y => ∃ x, P x ∧ enc a c x=y
structure Plain (a c i : Nat) (P : Board) : Prop where
  leg : Legal a c P
  no : ¬P (a-1)
  bound : i<a-c
  sub : split a c i P

theorem Plain.step (h : Plain a c i P) (x : Nat) : Plain a c i (cut a c P x) :=
  ⟨Front.cutAt h.leg (Nat.zero_le _),fun p => h.no p.1,h.bound,fun _ p => h.sub _ p.1⟩

theorem Plain.classify (h : Plain a c i P) (p : P x) :
    (x<a-c ∨ a≤x ∧ x<a+i) ∧ enc a c x=x+a ∨
    (2*a+1-c+i≤x ∧ x<2*a-1 ∧ enc a c x=x+a-1) := by
  have k := h.leg.1 x p
  unfold second hole at k
  have n : x≠a-1 := fun e => h.no (e ▸ p)
  have := h.bound
  have b := h.sub _ p
  unfold enc
  split <;> omega

theorem Plain.rel (h : Plain a c i P) (px : P x) (py : P y) :
    D a (c+1) (enc a c x) (enc a c y) ↔ D a c x y := by
  have := h.bound
  unfold D
  rcases h.classify px with ⟨_,e⟩ | ⟨_,_,e⟩ <;>
    rcases h.classify py with ⟨_,f⟩ | ⟨_,_,f⟩ <;> rw [e,f] <;> omega

theorem Plain.move (h : Plain a c i P) (px : P x) :
    image a c (cut a c P x) = cut a (c+1) (image a c P) (enc a c x) := by
  funext y; apply propext
  constructor
  · rintro ⟨z,⟨p,n⟩,rfl⟩
    exact ⟨⟨_,p,rfl⟩,mt (h.rel px p).mp n⟩
  rintro ⟨⟨z,p,rfl⟩,n⟩
  exact ⟨_,⟨p,mt (h.rel px p).mpr n⟩,rfl⟩

theorem Plain.transport (h : Plain a c i P) :
    Lose a c P ↔ Loss a (c+1) off (image a c P) := by
  induction d : count P (2*a) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have aux (x) (p : P x) : Lose a c (cut a c P x) ↔
        Loss a (c+1) off (cut a (c+1) (image a c P) (enc a c x)) := by
      rw [←h.move p]
      have := h.bound
      have := h.sub x p
      exact ih _ (d ▸ dropSize a c p _ (by omega)) (h.step x) rfl
    unfold Lose; rw [recursion,recursion]
    constructor
    · rintro ⟨_,n⟩
      refine ⟨fun f => f,?_⟩
      rintro ⟨_,⟨x,p,rfl⟩,w⟩
      exact n ⟨x,p,(aux x p).mpr w⟩
    rintro ⟨_,n⟩
    refine ⟨fun f => h.no f.1,?_⟩
    rintro ⟨x,p,w⟩
    exact n ⟨_,⟨x,p,rfl⟩,(aux x p).mp w⟩

theorem Plain.shape (s : Size a c) (h : Plain a c i P) :
    Gap.Shape a (c+1) (image a c P) := by
  have := s.offset; have := s.width; have := h.bound
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · rintro _ ⟨x,p,rfl⟩
    rcases h.classify p with ⟨_,e⟩ | ⟨_,_,e⟩ <;> rw [e] <;> omega
  · rintro _ ⟨x,p,rfl⟩ y l u d
    have q : P (y-a) := by
      apply h.leg.2.2 _ p _ (.inl (by omega))
      unfold D at *
      rcases h.classify p with ⟨_,e⟩ | ⟨_,_,e⟩ <;> omega
    exact ⟨_,q,by unfold enc;split <;> omega⟩
  · rintro _ ⟨x,p,rfl⟩
    rcases h.classify p with ⟨_,e⟩ | ⟨_,_,e⟩ <;> omega
  · rintro _ _ _ ⟨x,p,rfl⟩ _ _ _ ⟨y,q,rfl⟩
    have := h.classify p; have := h.classify q
    omega
#print axioms Plain.transport
#print axioms Plain.shape
end
end Rim.Fans
