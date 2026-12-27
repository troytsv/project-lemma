import DuoPassStrand
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

set_option maxHeartbeats 2000000
variable {u v : Nat}

def active (a m x : Nat) := (3*a<x ∧ x≤3*a+m) ∨ 4*a-m≤x

def outerMove (a m x : Nat) :=
  if x≤3*a+m then
    (if x=3*a+2 then 3*a+1
     else if x=3*a+1 ∨ (x-3*a)%2=0 then 3*a+m+2 else 5*a+1)
  else if x=4*a-1 then 3*a+1
  else if x<4*a then 3*a+m
  else if x≤4*a+1 then 4*a+m+1
  else if x≤4*a+m then 5*a-m+3
  else if x<5*a-m+2 then 4*a
  else if x=5*a-m+2 then 4*a+1
  else if x<5*a then 4*a+m
  else 3*a+3

theorem bareRange (p : bare a c x) : (x<5*a ∧ x≠4*a+2) ∨ x=5*a+1 := by
  unfold bare board nil at p; simp at p; omega

theorem legal (s : Params a c r m) (h : 10≤m) (e : active a m x) (p : bare a c x) :
    cut a c (bare a c) x (outerMove a m x) ∧
    ∀ z, 6*a+2-m≤z → z<6*a → D a c x z ∨ D a c (outerMove a m x) z := by
  have := s.cm; have := s.length; have := s.away
  have k := bareRange p
  unfold active at e
  have t : 2*a≤outerMove a m x ∧
      (outerMove a m x<5*a ∧ outerMove a m x≠4*a+2 ∨ outerMove a m x=5*a+1) ∧
      ¬D a c x (outerMove a m x) := by
    unfold D outerMove; repeat' split
    all_goals omega
  refine ⟨⟨?_,t.2.2⟩,?_⟩
  · rcases t.2.1 with g|g
    · refine .inl ⟨g.1,?_,g.2,g.2⟩
      rw [show outerMove a m x=2*a+(outerMove a m x-2*a) by have := t.1; omega]
      exact fullAfter (complete s) (by omega) _
    exact .inr (.inl (by omega))
  intro z u v
  unfold outerMove D; repeat' split
  all_goals omega

theorem pivot (s : Params a c r m) (h : 10≤m) (e : active a m x) (p : bare a c x)
    (d : ¬D a c x (5*a+1)) (g : ¬D a c (outerMove a m x) (5*a+1)) :
    ∃ u v, joints m u v ∧
      ((x=4*a+u ∧ outerMove a m x=5*a-m-1+v) ∨
       (outerMove a m x=4*a+u ∧ x=5*a-m-1+v)) := by
  have := s.cm; have := s.length; have := s.away
  have k := bareRange p
  unfold active at e
  have n : (4*a+3≤x ∧ x≤4*a+m ∧ outerMove a m x=5*a-m+3) ∨
      (5*a-m+3≤x ∧ x<5*a ∧ outerMove a m x=4*a+m) := by
    unfold D at d g
    generalize k : outerMove a m x = t at g ⊢
    unfold outerMove at k
    repeat' split at k
    all_goals omega
  rcases n with z|z
  · exact ⟨x-4*a,4,by unfold joints; omega,.inl (by omega)⟩
  exact ⟨m,x+1+m-5*a,by unfold joints; omega,.inr (by omega)⟩

theorem pivotShape (s : Params a c r m) (h : 10≤m) (t : joints m u v) :
    duo a c (bare a c) (4*a+u) (5*a-m-1+v) = upon a c (strand a m u v) := by
  have := s.cm; have := s.length; have := s.away
  unfold joints at t
  funext z; apply propext
  unfold duo cut bare board nil upon strand D
  by_cases p : Physical.Board a c z
  · simp [p]; constructor <;> intro <;> omega
  have k : z<2*a := Nat.lt_of_not_ge (fun l => p (by
    rw [show z=2*a+(z-2*a) by omega]; exact fullAfter (complete s) (by omega) _))
  simp [p]; omega

#print axioms legal
#print axioms pivot
#print axioms pivotShape

end
end Screen.DuoPass

