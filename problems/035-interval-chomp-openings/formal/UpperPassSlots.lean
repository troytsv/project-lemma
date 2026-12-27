import UpperPassWord
namespace UpperPass
open Interval Rim
noncomputable section
variable {a c k m x y z i j : Nat} {P Q : Board}

structure Frame (a c k m : Nat) : Prop where
  size : Size a c
  cm : c=m+1
  ak : a=k+4+m

theorem Frame.arith (s : Frame a c k m) :
    c=m+1 ∧ a=k+4+m ∧ 9≤m ∧ 2*m≤k ∧ m%2=1 ∧ k%2=0 := by
  obtain ⟨⟨_,_,_,_⟩,_,_⟩ := s
  omega

def left (a k m : Nat) := 3*a+k+4-m
def right (a k : Nat) := 3*a+k-1

def slot (a k m i x : Nat) :=
  (i<5 ∧ x=a+k+i) ∨ (i=5 ∧ x=2*a-1) ∨
  (6≤i ∧ i<11 ∧ x+7=2*a+k+i) ∨
  (11≤i ∧ i<15 ∧ x+m+11=3*a+k+i) ∨
  (i=15 ∧ left a k m≤x ∧ x<right a k) ∨
  (16≤i ∧ i<21 ∧ x+17=3*a+k+i)

set_option maxHeartbeats 2000000 in
theorem exactCut (s : Frame a c k m) (sx : slot a k m i x) (sy : slot a k m j y)
    (ne : i≠15 ∨ j≠15) :
    ¬D a c x y ↔ j≠i ∧ survive i j := by
  have := s.arith
  unfold slot left right at sx sy
  unfold survive D
  repeat' first | split
  all_goals try rw [and_true]
  all_goals rcases sx with h|h|h|h|h|h <;> omega

theorem unique (sx : slot a k m i x) (sy : slot a k m i y)
    (h : i≠15) : x=y := by
  unfold slot at *
  omega

def Code (a k m : Nat) (P : Board) (z : Nat) :=
  ∀ j, j<21 → (z.testBit j ↔
    if j=15 then pop P (left a k m) (right a k)%2=1 else ∃ y, slot a k m j y ∧ P y)

theorem Code.move (h : Code a k m P z) (hi : i<21) (live : z.testBit i) :
    ∃ x, slot a k m i x ∧ P x := by
  have w := (h _ hi).mp live
  split at w
  · obtain ⟨x,l,r,p⟩ := popPoint (show pop P (left a k m) (right a k)≠0 by omega)
    exact ⟨x,by unfold slot; omega,p⟩
  exact w

end
end UpperPass
