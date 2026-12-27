import EightHeadChainData
import TinyEightSignals
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

def edge (a g:Nat) := if g=3 then a-15 else a-16
def stock (a:Nat) (P:Board) := pop P (a+6) (2*a-7)
def First (a:Nat) (P:Board) (t:Nat) :=
  stock a P=0 ∨ (a+6≤t ∧ t<2*a-7 ∧ P t ∧ ∀ z,a+6≤z → z<t → ¬P z)
abbrev stable := z4

def table (g e f k t:Nat) :=
  if e=1 then z1 g (f%2) (k%2) (t%2)
  else if e=2 then z2 g (f%2) (k%2) (t%2)
  else stable g ((e+f)%2) (k%2) (t%2)

def chosen (g e f k t m:Nat) := (table g e f k t).testBit (m/64)=true
theorem chosen_large (h:4≤e) :
    chosen g e f k t m ↔ (stable g ((e+f)%2) (k%2) (t%2)).testBit (m/64) := by
  rw [chosen,table,ite_eq_right (by omega),ite_eq_right (by omega)]

def terminal (g e f:Nat) :=
  if g=3 then Cube.Head.ledger e f else Cube.Next.ledger e f

def pass (g e f k t m:Nat) :=
  if k=0 then (terminal g e f).testBit m = true else chosen g e f k t m
end
end Interval.Eight.Chain
