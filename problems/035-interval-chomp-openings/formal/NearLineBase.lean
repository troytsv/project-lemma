import Transport
import StrandField
namespace NearRim
open Interval
export Rim (first popAdd popVoid survives cPop dPop)
structure Size (a c : Nat) : Prop where
  offset : 10≤c
  width : a+1=3*c
  even : c%2=0
  odd : a%2=1
def second (a c : Nat) := hole (c+1) (a-1)
def fan (a : Nat) (P : Board) :=
  (¬P 0 ∧ P (a-1)) ∨ (P 0 ∧ ((¬P (a-1) ∧ ¬P a) ∨
    (¬(P 1 ↔ P 2) ∧ ¬(P (a-1) ↔ P a) ∧ ¬P (a+1) ∧ ¬P (a+2))))
end NearRim
