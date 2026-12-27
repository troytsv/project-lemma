import Rim

namespace Rim
open Interval
noncomputable section

variable {a c x : Nat} {P : Board}

theorem proper (P : Board) (x : Nat) : bit P x ≤ 1 := by
  have := digit P x; omega

theorem front3 (P : Board) :
    front P = 3 ↔ P 0 ∧ P 1 ∧ ¬P 2 := by
  unfold front
  rcases digit P 0 with ⟨e0,p0⟩|⟨e0,p0⟩ <;>
    rcases digit P 1 with ⟨e1,p1⟩|⟨e1,p1⟩ <;>
    rcases digit P 2 with ⟨e2,p2⟩|⟨e2,p2⟩ <;>
    simp [e0,e1,e2,p0,p1,p2]

theorem front5 (P : Board) :
    front P = 5 ↔ P 0 ∧ ¬P 1 ∧ P 2 := by
  unfold front
  rcases digit P 0 with ⟨e0,p0⟩|⟨e0,p0⟩ <;>
    rcases digit P 1 with ⟨e1,p1⟩|⟨e1,p1⟩ <;>
    rcases digit P 2 with ⟨e2,p2⟩|⟨e2,p2⟩ <;>
    simp [e0,e1,e2,p0,p1,p2]

theorem front7 (P : Board) :
    front P = 7 ↔ P 0 ∧ P 1 ∧ P 2 := by
  unfold front
  rcases digit P 0 with ⟨e0,p0⟩|⟨e0,p0⟩ <;>
    rcases digit P 1 with ⟨e1,p1⟩|⟨e1,p1⟩ <;>
    rcases digit P 2 with ⟨e2,p2⟩|⟨e2,p2⟩ <;>
    simp [e0,e1,e2,p0,p1,p2]

theorem frontEq (_s : Size a c) (lo : 2 < x) : front (cut a c P x) = front P := by
  unfold front
  rw [bits (by omega),bits (by omega),bits (by omega)]
  repeat' first | split | omega

theorem backEq (s : Size a c) (lo : 2 < x) (b : x<a-3 ∨ a+2<x) :
    back a (cut a c P x) = back a P := by
  have := s.width
  unfold back
  rw [bits (by omega),bits (by omega),bits (by omega),bits (by omega),bits (by omega),bits (by omega)]
  repeat' first | split | omega

def smallBit (q : Nat) := q=9 ∨ q=10
def twoBit (q : Nat) := q=11 ∨ q=13 ∨ q=14
def normal (q : Nat) := smallBit q ∨ q=15 ∨ q=23


theorem backSpec (s : Size a c) (P : Board) (j : Nat) (h : j<6) :
    bit P (a-3+j) = (back a P / (2^j))%2 := by
  have := s.width; have := s.offset
  have b1 := proper P (a-3)
  have b2 := proper P (a-2)
  have b3 := proper P (a-1)
  have b4 := proper P a
  have b5 := proper P (a+1)
  have b6 := proper P (a+2)
  unfold back
  have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Nat.add_zero,Nat.pow_zero,Nat.div_one]; omega
  · rw [show a-3+1=a-2 by omega]; omega
  · rw [show a-3+2=a-1 by omega]; omega
  · rw [show a-3+3=a by omega]; omega
  · rw [show a-3+4=a+1 by omega]; omega
  · rw [show a-3+5=a+2 by omega]; omega

theorem backBound (P : Board) (a : Nat) : back a P < 64 := by
  have b1 := proper P (a-3); have b2 := proper P (a-2)
  have b3 := proper P (a-1); have b4 := proper P a
  have b5 := proper P (a+1); have b6 := proper P (a+2)
  unfold back
  omega

theorem eraseOne (s : Size a c) (j : Nat) (h : j<5) (p : P (a-3+j)) :
    back a (cut a c P (a-3+j)) = back a P - 2^j := by
  have := s.width; have := s.offset
  have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  unfold back
  rw [bits (by omega),bits (by omega),bits (by omega),bits (by omega),bits (by omega),bits (by omega)]
  rcases e with rfl|rfl|rfl|rfl|rfl
  · rw [show a-3+0=a-3 by omega] at p ⊢
    rw [ite_eq_left rfl,
        ite_eq_right (show a-2≠a-3 by omega),
        ite_eq_right (show a-1≠a-3 by omega),
        ite_eq_right (show a≠a-3 by omega),
        ite_eq_right (show a+1≠a-3 by omega),
        ite_eq_right (show a+2≠a-3 by omega),bit1 p]
    omega
  · rw [show a-3+1=a-2 by omega] at p ⊢
    rw [ite_eq_right (show a-3≠a-2 by omega),
        ite_eq_left rfl,
        ite_eq_right (show a-1≠a-2 by omega),
        ite_eq_right (show a≠a-2 by omega),
        ite_eq_right (show a+1≠a-2 by omega),
        ite_eq_right (show a+2≠a-2 by omega),bit1 p]
    omega
  · rw [show a-3+2=a-1 by omega] at p ⊢
    rw [ite_eq_right (show a-3≠a-1 by omega),
        ite_eq_right (show a-2≠a-1 by omega),
        ite_eq_left rfl,
        ite_eq_right (show a≠a-1 by omega),
        ite_eq_right (show a+1≠a-1 by omega),
        ite_eq_right (show a+2≠a-1 by omega),bit1 p]
    omega
  · rw [show a-3+3=a by omega] at p ⊢
    rw [ite_eq_right (show a-3≠a by omega),
        ite_eq_right (show a-2≠a by omega),
        ite_eq_right (show a-1≠a by omega),
        ite_eq_left rfl,
        ite_eq_right (show a+1≠a by omega),
        ite_eq_right (show a+2≠a by omega),bit1 p]
    omega
  · rw [show a-3+4=a+1 by omega] at p ⊢
    rw [ite_eq_right (show a-3≠a+1 by omega),
        ite_eq_right (show a-2≠a+1 by omega),
        ite_eq_right (show a-1≠a+1 by omega),
        ite_eq_right (show a≠a+1 by omega),
        ite_eq_left rfl,
        ite_eq_right (show a+2≠a+1 by omega),bit1 p]
    omega
end
end Rim
