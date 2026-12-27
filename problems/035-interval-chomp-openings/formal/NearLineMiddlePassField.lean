import NearLineMiddlePassNine

namespace NearPass
open Interval NearRim
noncomputable section

variable {a c x : Nat} {P : Board} {y : Bool}

def top (a c : Nat) := Frozen a c (first a c) (4*a-3) (second a c)
def move (a : Nat) (y : Bool) := if y then 3*a-2 else 3*a
def low (a c : Nat) (y : Bool) := move a y + 2*a + 1 - c
def point (a : Nat) (i : Fin 9) :=
  if i.val < 3 then 4*a-3+i.val else 5*a-6+(i.val-3)

open Classical in
def read (a : Nat) (P : Board) : Word := fun i => decide (P (point a i))

@[simp] theorem read_true (i : Fin 9) : read a P i ↔ P (point a i) := by
  simp [read]

structure After (a c : Nat) (y : Bool) (P : Board) : Prop where
  stays : Front a c (first a c) 0 P
  base : ∀ x, x<4*a-3 → (P x ↔ cut a c (first a c) (move a y) x)
  clip : ∀ x, P x → ¬D a c (move a y) x
  full : ∀ x, low a c y ≤ x → x < 5*a-6 → P x

theorem onStrip (s : Size a c) (h : top a c P)
    (l : 5*a-3-c ≤ x) (u : x<5*a-4) : P x := by
  have := s.offset; have := s.width
  apply h.2 x (.inr (by omega))
  rintro ⟨i,v,e⟩
  unfold second hole at v
  omega

theorem enters (s : Size a c) (h : top a c P) (y : Bool) :
    After a c y (cut a c P (move a y)) := by
  have := s.offset; have := s.width
  have g : Front a c (first a c) 0 P := ⟨h.1.1,by omega,h.1.2.2⟩
  refine ⟨g.cutAt (Nat.zero_le _),?_,fun _ t => t.2,?_⟩
  · intro x l
    exact and_congr_left (fun _ => ⟨h.1.1 x,h.1.2.1 x l⟩)
  intro x l u
  unfold low move at l
  refine ⟨onStrip s h (by split at l <;> omega) (by omega),?_⟩
  unfold D move
  split at l <;> split <;> first | omega | contradiction

theorem boolNot (b : Bool) : (!b)=true ↔ ¬b=true := by cases b <;> decide

theorem clips (s : Size a c) (h : After a c y P) : ok y (read a P) := by
  have := s.offset; have := s.width
  have up : ∀ i j : Fin 9, i.val<3 → 6+i.val≤j.val → P (point a j) → P (point a i) := by
    intro i j il jl v
    apply h.stays.2.2 _ v
    · exact .inr (by unfold point; split <;> omega)
    unfold point D; split <;> split <;> omega
  have m : y → ¬P (point a 1) ∧ ¬P (point a 2) := by
    intro t
    constructor <;> intro p <;> apply h.clip _ p <;> simp [D,point,move,t] <;> omega
  have branch {A B : Prop} (k : ¬A → B) : A ∨ B := (Classical.em A).imp_right k
  simp only [ok,Bool.and_eq_true,Bool.or_eq_true,boolNot,
    read_true]
  exact ⟨⟨⟨branch (fun k => m (Classical.byContradiction k)),
    branch (fun k => ⟨⟨fun t=>k (up 0 6 (by decide) (by decide) t),
      fun t=>k (up 0 7 (by decide) (by decide) t)⟩,fun t=>k (up 0 8 (by decide) (by decide) t)⟩)⟩,
    branch (fun k=>⟨fun t=>k (up 1 7 (by decide) (by decide) t),
      fun t=>k (up 1 8 (by decide) (by decide) t)⟩)⟩,
    branch (fun k t=>k (up 2 8 (by decide) (by decide) t))⟩

theorem pack_preserved (s : Size a c) (h : After a c y P) (i : Fin 9) :
    After a c y (cut a c P (point a i)) := by
  have := s.offset; have := s.width
  refine ⟨h.stays.cutAt (Nat.zero_le _),?_,fun _ t=>h.clip _ t.1,?_⟩
  · intro x u
    rw [←h.base x u]
    exact ⟨fun k=>k.1,fun k=>⟨k,by unfold D point; split <;> omega⟩⟩
  intro x l u
  refine ⟨h.full _ l u,?_⟩
  unfold low move at l
  unfold D point
  split <;> split at l <;> omega

theorem step (s : Size a c) (P : Board) (i : Fin 9) :
    read a (cut a c P (point a i)) = remove (read a P) i := by
  have := s.offset; have := s.width
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [remove,Bool.and_eq_true,boolNot,read_true]
  apply and_congr_right
  intro _
  apply not_congr
  simp only [D,point,hit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Fin.ext_iff]
  split <;> split <;> omega

theorem partition (s : Size a c) (h : After a c y P) (p : P x) (l : 4*a-3 ≤ x) :
    (low a c y ≤ x ∧ x < 5*a-6) ∨ ∃ i : Fin 9, x=point a i := by
  have := s.offset; have := s.width
  have g := h.clip _ p
  unfold move D at g
  by_cases u : x<4*a
  · right
    exact ⟨⟨x-(4*a-3),by omega⟩,by simp only [point]; split <;> omega⟩
  by_cases t : x<5*a-6
  · left; unfold low move; split <;> split at g <;> first | omega | contradiction
  right
  refine ⟨⟨x-(5*a-6)+3,by split at g <;> omega⟩,?_⟩
  simp only [point]; split <;> omega

end
end NearPass
