import EightHeadNextSignal
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

theorem unique (v:View a P m) (w:View a P n) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b:j<19
  · exact Bool.eq_iff_iff.mpr ((v.read j b).trans (w.read j b).symm)
  have :=Nat.pow_le_pow_right (by decide:0<2) (by omega:19≤j)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.small this),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.small this)]

theorem gTrig_read (v:View a P m) :
    gTrig a P ↔ lowGate.testBit m ∨
      pop P 6 (a-16)=0 ∧ (highGate (pop P (a-16) (a-7))).testBit m := by
  refine ⟨?_,fun h=>⟨m,v,h⟩⟩
  rintro ⟨n,w,h⟩
  rwa [unique v w]

structure Stage (a:Nat) (P:Board) : Prop where
  f : Closed a P
  cap : ∀ z,P z → z<2*a+6
  gap : ∀ z,a+6≤z → z<a+(a-16) → ¬P z
  full : ∀ z,a-8≤z → z<a-2 → P z

def east (a:Nat) (P:Board) := pop P (a+(a-16)) (a+(a-7))
def Law (a:Nat) := ∀ {P : Board} {m:Nat}, Stage a P → View a (slide a allPts P) m →
    (Loss a 8 (Fedge a) P ↔ (ledger (east a P) (pop P 0 a)).testBit m)

#print axioms gTrig_read
end
end Interval.Eight.Next
