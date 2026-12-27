import TinyFiveSpec

namespace Interval.Rotor

def span (F : Form) : Nat := F.head+2+F.tail
def norm (F : Form) (j : Nat) : Nat := if j = F.head+2 then F.head else j

def stage (F : Form) (a i : Nat) : Nat :=
  if i < F.head then i else if i + F.tail < a then F.head + (i-F.head)%2 else i + span F - a

def digit (u i : Nat) : Nat := (u >>> (16*i)) &&& 65535

abbrev Matrix := Nat → Nat

def step (B : Matrix) (j s h : Nat) : Nat := digit (B j) (4*s+h)
def dfa (F : Form) (B : Matrix) (a i s h : Nat) : Nat := step B (stage F a i) s h

variable {F : Form} {a i : Nat}

theorem stage_lt (ha : Fits F a) (hi : i < a) : stage F a i < span F := by
  have := F.lower
  have := F.right
  unfold Fits at ha
  unfold stage span
  (repeat' split) <;> omega

theorem stage_next (ha : Fits F a) (_hi : i < a) :
    norm F (stage F a (i+1)) = norm F (stage F a i + 1) := by
  unfold Fits at ha
  unfold norm stage span
  (repeat' split) <;> omega

theorem stage_wrap (ha : Fits F a) (_hi : i < a) :
    F.c-1-i = F.c-1-stage F a i := by
  have := F.left
  unfold Fits at ha
  unfold stage span
  (repeat' split) <;> omega

theorem stage_right (ha : Fits F a) (_hi : i < a)
    {w : Nat} (hw : w ≤ F.tail) : a ≤ i+w ↔ span F ≤ stage F a i+w := by
  unfold Fits at ha
  unfold stage span
  (repeat' split) <;> omega

theorem stage_zero (_ha : Fits F a) : stage F a 0 = 0 := by
  have := F.left
  have := F.lower
  exact ite_eq_left (by omega)

theorem stage_end (ha : Fits F a) : stage F a a = span F := by
  unfold Fits at ha
  unfold stage span
  (repeat' split) <;> omega

theorem stage_head (a : Nat) (hi : i < F.head) : stage F a i = i := by
  exact ite_eq_left hi

theorem stage_tail (ha : Fits F a) (tail : a ≤ i+F.tail) :
    stage F a i = i+span F-a := by
  unfold Fits at ha
  unfold stage span
  (repeat' split) <;> omega

theorem norm_zero (F : Form) : norm F 0 = 0 := by unfold norm; split <;> omega
theorem norm_end (F : Form) : norm F (span F) = span F := by
  have := F.lower
  have := F.right
  unfold norm span
  split <;> omega

#print axioms stage_next

end Interval.Rotor
