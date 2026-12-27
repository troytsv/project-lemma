import RegionCount
import Small

namespace Rim
open Interval

structure Size (a c : Nat) : Prop where
  offset : 10 ≤ c
  width : 3*c+1 ≤ a
  even : c%2=0
  odd : a%2=1

/-- Label 0 is C_b, labels 1,2 are X,Y; A_v is 3+v. -/
def initial (a c : Nat) := hole (a+4-2*c) (a-3)

noncomputable section

def N (c : Nat) (P : Board) := pop P 3 (c+1)
def O (a c : Nat) (P : Board) := pop P (c+1) (a+4-2*c)
def Z (a c : Nat) (P : Board) := pop P (a+2) (a+c+1)
def W (a c : Nat) (P : Board) := pop P (2*a+4-c) (2*a)

def front (P : Board) := bit P 0 + 2*bit P 1 + 4*bit P 2
def back (a : Nat) (P : Board) :=
  bit P (a-3) + 2*bit P (a-2) + 4*bit P (a-1) +
  8*bit P a + 16*bit P (a+1) + 32*bit P (a+2)

def mark (a c : Nat) (P : Board) :=
  ¬ Five.small (front P) (back a P) ∨
  ((bit P 0 + bit P 1 + bit P 2 + N c P)%2=0 ∧ Z a c P%2=0)

abbrev Won (a c : Nat) := Play a c (mark a c) true
abbrev Good (a c : Nat) := Loss a c (mark a c)

def Return (a c : Nat) (I : Mark) (P : Board) :=
  mark a c P ∨ ∃ x, P x ∧ (I (cut a c P x) ∨ Good a c (cut a c P x))

variable {a c x y : Nat} {P Q : Board} {I : Mark}

theorem reply (p : P y) (h : ¬D a c x y) (v : I (duo a c P x y)) :
    Return a c I (cut a c P x) := .inr ⟨y,⟨p,h⟩,.inl v⟩

theorem solved (p : P y) (h : ¬D a c x y) (v : Good a c (duo a c P x y)) :
    Return a c I (cut a c P x) := .inr ⟨y,⟨p,h⟩,.inr v⟩

theorem strategy (I : Mark) (closed : ∀ Q, I Q →
    ¬mark a c Q ∧ ∀ x, Q x → Return a c I (cut a c Q x)) (b : bounded P) (p : I P) :
    Good a c P := by
  obtain ⟨n,u⟩ := b
  induction s : count P n using Nat.strongRecOn generalizing P with
  | ind k ih =>
    obtain ⟨safe,v⟩ := closed _ p
    apply Play.all safe
    intro x h
    rcases v x h with j|⟨y,m,w|w⟩
    · exact .exit j
    · refine .pick m ?_
      have lt := dropSize a c m n (u y m.1)
      have lt' := dropSize a c h n (u x h)
      exact ih _ (Nat.lt_trans lt (s ▸ lt')) w (fun t d => u t d.1.1) rfl
    · exact .pick m w

theorem survives (h : P y) (b : y≠x) (l : y<x+a) : cut a c P x y :=
  ⟨h,by unfold D; omega⟩

theorem bits {k : Nat} (lt : k < x+a) :
    bit (cut a c P x) k = if k=x then 0 else bit P k := by
  by_cases v : k=x
  · subst k
    rw [bit0 (show ¬cut a c P x x from fun t => t.2 (.inl rfl)),ite_eq_left rfl]
  rw [ite_eq_right v]
  unfold bit
  rw [propext (show cut a c P x k ↔ P k from ⟨fun t => t.1, fun d => survives d v lt⟩)]

theorem cPop {l r : Nat} (hi : r≤x+a) (lo : x<l ∨ r≤x) :
    pop (cut a c P x) l r = pop P l r := by
  apply popEq
  intro t u v
  exact ⟨fun d => d.1, fun d => survives d (by omega) (by omega)⟩

theorem dPop {l r : Nat} (hi : r≤x+a) (lo : l≤x) (hr : x<r) (h : P x) :
    pop (cut a c P x) l r + 1 = pop P l r := by
  apply popDrop lo hr h
  intro t u v
  exact ⟨fun d => ⟨d.1,fun w => d.2 (.inl w.symm)⟩,
    fun d => survives d.1 d.2 (by omega)⟩

theorem zClear (s : Size a c) (le : x≤2) : Z a c (cut a c P x) = 0 := by
  obtain ⟨_,_,_,_⟩ := s
  unfold Z
  apply pop0
  intro t u v d
  apply d.2
  unfold D
  omega

theorem lowTip (s : Size a c) (le : x≤2) (p : P x)
    (h : (bit P 0 + bit P 1 + bit P 2 + N c P)%2=1) :
    Return a c I (cut a c P x) := by
  have size := s.width
  have co := s.offset
  left; right
  refine ⟨?_,by rw [zClear s le]⟩
  have n : N c (cut a c P x) = N c P := cPop (by omega) (by omega)
  rw [n,bits (by omega),bits (by omega),bits (by omega)]
  have b := bit1 p
  have e : x=0 ∨ x=1 ∨ x=2 := by omega
  rcases e with rfl|rfl|rfl <;> simp <;> omega

end
end Rim

