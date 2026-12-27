import EightHeadNextData
import EightHeadNextSpec
import TinyEightSpatial
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube
def lowKeep (x j:Nat) := decide (j<x ∨ 6+x≤j ∧ j<13+x)
def highKeep (r j:Nat) := decide (j<6+r)

def sieve (keep:Nat → Bool) (p:Nat) : Nat → Nat
  | 0 => p
  | i+1 => if keep i then sieve keep p i else duplicate 19 i (sieve keep p i)

def lowGate := either (fun x=>sieve (lowKeep x) (ledger 0 1) 19) 7
def highGate (f:Nat) := either (fun i=>sieve (highKeep (5+i)) (ledger f 1) 19) 2

theorem highGate_eq (f:Nat) : highGate f = highGate (f%2) := by
  unfold highGate ledger
  simp only [Nat.mod_mod]

def gTrig (a:Nat) (P:Board) : Prop :=
  ∃ m, View a P m ∧ (lowGate.testBit m ∨
    pop P 6 (a-16)=0 ∧ (highGate (pop P (a-16) (a-7))).testBit m)
end
end Interval.Eight.Next
