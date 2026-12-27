import EightHeadFrostEq
namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000

def trim (y i m:Nat) : Nat → Nat
  | 0 => m
  | j+1 => trim y i (let q:=11-y+i+j; if m.testBit q then m-2^q else m) j

def childF (y i m:Nat) := trim y i (m-2^i) (y-i)

theorem thin_ok (s:m<2^(12+y)) (l:y≤4) (b:i+r≤y ∨ r=0) (p:Nat) :
    (thin y i p r).testBit m=p.testBit (trim y i m r) := by
  induction r generalizing m with
  | zero => rfl
  | succ j ih =>
    rw [thin,trim,dup_ok (by omega) s]
    apply ih
    · split; exact Nat.lt_of_le_of_lt (Nat.sub_le ..) s;exact s
    omega

theorem trim_iff (y i m r j:Nat) :
    (trim y i m r).testBit j ↔ m.testBit j ∧ (j<11-y+i ∨ 11-y+i+r≤j) := by
  induction r generalizing m with
  | zero =>
    rw [trim]; exact (and_iff_left (by omega)).symm
  | succ r ih =>
    rw [trim,ih]
    simp only [Cube.swap]
    by_cases p:m.testBit j=true <;> simp [p] <;> omega

theorem childF_iff (b:m.testBit i) (l:y≤4) (j:Nat) :
    (childF y i m).testBit j ↔ m.testBit j ∧ j≠i ∧ (y≤i ∨ j<11-y+i ∨ 11≤j) := by
  rw [childF,trim_iff,erase b]
  by_cases p:m.testBit j=true <;> simp [p] <;> omega

theorem trial_ok (s:m<2^(12+y)) (l:y≤4) (u:i<12+y) (w:Nat) (A:Nat→Nat) :
    (trial y w A i).testBit m ↔ m.testBit i ∧ (A (tail y i w)).testBit (childF y i m) := by
  rw [trial,lift_ok u s,Bool.and_eq_true,thin_ok (Nat.lt_of_le_of_lt (Nat.sub_le ..) s) l (by omega)]
  rfl
end
end Interval.Eight.Frost
