module

public import Chomp026.Phase

@[expose] public section

namespace Six
variable {a i : Nat}

theorem stage_lt (_ha : 39 ≤ a) (_ho : a % 2 = 1) (_hi : i < a) : stage a i < 41 := by
  unfold stage
  (repeat' split) <;> omega

theorem stage_next (ha : 39 ≤ a) (ho : a % 2 = 1) (_hi : i < a) :
    norm (stage a (i+1)) = norm (stage a i + 1) := by
  unfold norm stage
  (repeat' split) <;> omega

theorem stage_wrap (_ha : 39 ≤ a) (_ho : a % 2 = 1) (_hi : i < a) :
    5-i = 5-stage a i := by
  unfold stage
  (repeat' split) <;> omega

theorem stage_right (ha : 39 ≤ a) (_ho : a % 2 = 1) (_hi : i < a)
    {w : Nat} (hw : w ≤ 7) : a ≤ i+w ↔ 41 ≤ stage a i+w := by
  unfold stage
  (repeat' split) <;> omega

theorem stage_zero (_ha : 39 ≤ a) (_ho : a % 2 = 1) : stage a 0 = 0 := by
  rfl

theorem stage_end (ha : 39 ≤ a) (_ho : a % 2 = 1) : stage a a = 41 := by
  unfold stage
  (repeat' split) <;> omega

theorem stage_head (a : Nat) (hi : i < 15) : stage a i = i := by
  exact ite_eq_left hi

theorem stage_middle (head : 15 ≤ i) (tail : i+24 < a) :
    stage a i = 15+(i-15)%2 := by
  unfold stage
  rw [ite_eq_right (by omega : ¬i<15),ite_eq_left tail]

theorem stage_tail (ha : 39 ≤ a) (tail : a ≤ i+24) :
    stage a i = i+41-a := by
  unfold stage
  (repeat' split) <;> omega

#print axioms stage_lt
#print axioms stage_next
#print axioms stage_wrap
#print axioms stage_right
#print axioms stage_zero
#print axioms stage_end

end Six
