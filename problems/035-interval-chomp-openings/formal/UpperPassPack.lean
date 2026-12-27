import UpperPassBridge
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

def pack (u v : Nat) := Five.pack 31 1 (3+4*u) (15+16*(1-v%2)+32*(v/2))

theorem packing (h : u<8) (v i : Nat) :
    (pack u v).testBit i =
    if i<8 then true else if i<11 then u.testBit (i-8)
    else if i<15 then true else if i=15 then !(v.testBit 0) else v.testBit (i-15) := by
  have e : pack u v = 2^15*(2*(v/2)+(1-v%2))+(2^11*15+(2^8*u+255)) := by
    unfold pack Five.pack; omega
  rw [e,Nat.testBit_two_pow_mul_add (i:=15) _ (by omega),
    Nat.testBit_two_pow_mul_add (i:=11) _ (by omega),Nat.testBit_two_pow_mul_add (i:=8) _ (by decide)]
  have t : Nat.testBit 255 i = decide (i<8) := Nat.testBit_two_pow_sub_one 8 i
  have g : Nat.testBit 15 (i-11) = decide (i-11<4) := Nat.testBit_two_pow_sub_one 4 _
  rw [t,g]
  by_cases a : i<8
  · simp [a,show i<11 by omega,show i<15 by omega]
  by_cases b : i<11
  · simp [a,b,show i<15 by omega]
  by_cases c : i<15
  · simp [a,b,c,show i-11<4 by omega]
  by_cases d : i=15
  · subst i
    simp [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one v with h|h <;> simp [h]
  simp only [ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]
  rw [show i-15=(i-16)+1 by omega,Nat.testBit_succ,Nat.testBit_succ,
    show (2*(v/2)+(1-v%2))/2=v/2 by omega]

def board (a c k : Nat) (P : Board) := slide (2*a+k+1) (initial a c) P

theorem frontBound (Q : Board) : front Q<8 := by
  have := proper Q 0; have := proper Q 1; have := proper Q 2
  unfold front; omega

theorem frontBit (Q : Board) (h : i<3) : (front Q).testBit i ↔ Q i := by
  have x := proper Q 0; have y := proper Q 1; have z := proper Q 2
  have e : bit Q i = (front Q/2^i)%2 := by
    unfold front
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp <;> omega
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,←e]
  rcases digit Q i with ⟨v,p⟩|⟨v,p⟩ <;> simp [v,p]

theorem backBit (s : Size a c) (Q : Board) (h : i<6) : (back a Q).testBit i ↔ Q (a-3+i) := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,←backSpec s Q i h]
  rcases digit Q (a-3+i) with ⟨v,p⟩|⟨v,p⟩ <;> simp [v,p]

end
end UpperPass
