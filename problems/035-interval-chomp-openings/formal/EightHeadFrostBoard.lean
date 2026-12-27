import EightHeadFrostThin
import EightJetDigits
namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000

def slot (a y i:Nat) :=
  if i<5 then if i<y then i else i+1 else if i<11 then a-11+y+i else i-5
def upper (a y j:Nat) := 2*a-7+y+j

structure Fibre (a y:Nat) (P:Board) (m w:Nat) : Prop where
  hole : ¬P y
  core : ∀ z,y+7≤z → z<a-6+y → P z
  cap : ∀ z,P z → z<a+y ∨ 2*a-7+y≤z ∧ z<2*a+y
  ms : m<2^(12+y)
  read : ∀ i,i<12+y → (m.testBit i ↔ P (slot a y i))
  ws : w<128
  high : ∀ j,j<7 → (w.testBit j ↔ P (upper a y j))

variable (lo:31≤a) (hy:y=2∨y=4)
include lo hy

omit hy in
theorem slot_bound (l:i<12+y):slot a y i<a+y := by unfold slot;split <;> split <;>omega

theorem slot_rel (l:i<12+y) (u:j<12+y) :
    ¬D a 8 (slot a y i) (slot a y j) ↔ j≠i ∧ (y≤i ∨ j<11-y+i ∨ 11≤j) := by
  unfold D slot;split <;>split <;>split <;>split <;>omega

theorem upper_rel (l:i<12+y) (u:j<7) :
    (tail y i w).testBit j ↔ w.testBit j ∧ ¬D a 8 (slot a y i) (upper a y j) := by
  have sh (z:Nat) : ((w >>> z) <<< z).testBit j ↔ w.testBit j ∧ z≤j := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight]
    by_cases q:z≤j
    · rw [show z+(j-z)=j by omega,and_iff_left q,and_iff_right q]
    simp [q]
  unfold tail
  split <;> first | rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] | skip
  · rw [and_comm];apply and_congr_right;intro _;unfold slot D upper;split <;>try split
    all_goals omega
  split
  · rw [sh];apply and_congr_right;intro _;unfold slot D upper;split <;>try split
    all_goals omega
  split
  · rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,and_comm]
    apply and_congr_right;intro _;unfold slot D upper;split <;>try split
    all_goals omega
  rw [sh];apply and_congr_right;intro _;unfold slot D upper;split <;>try split
  all_goals omega

omit lo hy in
theorem tail_small (s:w<128):tail y i w<128 := by
  unfold tail
  have sh (z:Nat) : (w >>> z) <<< z ≤w := by rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq];exact Nat.div_mul_le_self .. 
  split
  · exact Nat.lt_of_le_of_lt (Nat.mod_le ..) s
  split
  · exact Nat.lt_of_le_of_lt (sh _) s
  split
  · exact Nat.lt_of_le_of_lt (Nat.mod_le ..) s
  exact Nat.lt_of_le_of_lt (sh _) s
end
end Interval.Eight.Frost
