import Lock
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

def board (a c i x l u : Nat) (W C : Board) : Board := fun y =>
  (y<5*a ∧ Physical.Board a c y ∧ y≠4*a+i ∧ y≠4*a+x) ∨
  (5*a+l≤y ∧ y<5*a+u) ∨ W y ∨ C y

def zs (a m i : Nat) (Q : Board) : Board := fun y =>
  6*a+i-m≤y ∧ y<6*a ∧ Q (y-base a m)

def cs (a m i : Nat) (Q : Board) : Board := fun y =>
  6*a≤y ∧ y<6*a+i ∧ Q (y-base a m)

theorem root (s : Params a c r m) (v : slot m i) (Q : Board) :
    cut a c (seed a c m Q) (4*a+i) =
    board a c i i 0 i (zs a m i Q) (cs a m i Q) := by
  have := s.cm
  have := s.length
  have := s.away
  unfold slot at v
  funext y; apply propext
  unfold cut seed Blocks.fill clip D board zs cs base
  by_cases g : y<5*a
  · by_cases u : Physical.Board a c y <;> simp [u] <;> constructor <;> intro <;> omega
  have p : Physical.Board a c y := by
    rw [show y=2*a+(y-2*a) by omega]
    exact fullAfter (complete s) (by omega) _
  by_cases u : Q (y-(5*a+m-2)) <;> simp [p,u] <;> constructor <;> intro <;> omega

theorem popShift (d l u : Nat) (h : ∀ j, l≤j → j<u → (W (d+j) ↔ Q j)) :
    pop W (d+l) (d+u)=pop Q l u := by
  induction u with
  | zero =>
    rw [pop0 (P:=W) (by intros; omega),pop]
  | succ u ih =>
    rw [←Nat.add_assoc,pop,pop,ih (by intros; apply h <;> omega)]
    by_cases k : l≤u
    · rw [ite_eq_left k,ite_eq_left (by omega)]
      unfold bit; rw [h u k (by omega)]
    rw [ite_eq_right k,ite_eq_right (by omega)]

theorem countTwo (s : Params a c r m) (Q : Board) :
    pop (zs a m 2 Q) (6*a+2-m) (6*a)=strip r m Q := by
  have := s.length
  have := s.away
  have := s.size
  unfold strip edge
  have z := popShift (W:=zs a m 2 Q) (Q:=Q) (base a m) (r+4-m) (r+2) (by
    intro j v u
    unfold zs; rw [Nat.add_sub_cancel_left]
    unfold base; exact (and_iff_right (by omega)).trans (and_iff_right (by omega)))
  unfold base at z
  rwa [show 5*a+m-2+(r+4-m)=6*a+2-m by omega,
    show 5*a+m-2+(r+2)=6*a by omega] at z

#print axioms root
#print axioms countTwo

end
end Screen.DuoPass

