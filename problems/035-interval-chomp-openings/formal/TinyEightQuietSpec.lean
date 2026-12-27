import TinyEightSignals
namespace Interval.Eight.Regular

def brief (a:Nat) (P:Board) : Prop :=
  (¬P (a+1) ∧ ¬P (a+2) ∧ ¬P (a+3)) ∨
  (P (a+1) ∧ P (a+2) ∧ ¬P (a+3)) ∨
  (P (a+1) ∧ ¬P (a+2) ∧ P (a+3)) ∨
  (¬P (a+1) ∧ P (a+2) ∧ P (a+3)) ∨
  (P (a+1) ∧ P (a+2) ∧ P (a+3) ∧ (P (a+4) ∨ P (a+5)))

structure Calm (a g j : Nat) (P:Board) : Prop extends Base a g j P where
  stopU : ∀ z,P z → z<a+j
  gone : ¬P a
  near : brief a P
  even : pop P a (a+j)%2=0
  guard : j=a-3 → P (a+2) → P (2*a-4) → P (a+1)

def Pairing (a:Nat) := ∀ {P g j x}, Calm a g j P → a≤x → P x →
  ∃ y, cut a 8 P x y ∧ Calm a g j (duo a 8 P x y)
end Interval.Eight.Regular
