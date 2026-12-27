import DuoPassShapes
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

set_option maxHeartbeats 1400000

def midMove (a m j x : Nat) :=
  if x=4*a+1 then 3*a+m
  else if x<4*a+m then 6*a+1
  else if x=5*a-m+2 then 5*a-m+j
  else if x<5*a then 4*a
  else if x=5*a then 6*a-1
  else if x=5*a+1 then 3*a+2
  else if x<6*a then 5*a
  else 4*a+3

theorem midStep (s : Params a c r m) (h : 10≤m) (u : 4≤j) (v : j≤m-2) (l : 4*a<x)
    (k : middle a m j x) : typed a c (middle a m j) x (midMove a m j x) ∧
      clear a c (middle a m j) x (midMove a m j x) := by
  have := s.cm; have := s.length; have := s.away
  unfold middle at k
  unfold typed clear middle D midMove
  repeat' split
  all_goals constructor
  all_goals first | omega | intros; omega

theorem mid (s : Params a c r m) (h : 10≤m) (u : 4≤j) (v : j≤m-2)
    (t : Lower a c m (upon a c (middle a m j)) (midMove a m j)) :
    Loss a c off (upon a c (middle a m j)) := by
  apply solveFixed s (by omega) (midClosed s h u v).valid t
  intro x l k
  obtain ⟨f,w⟩ := midStep s h u v l k.1
  exact ⟨f.valid s,w.valid⟩

theorem peel (s : Params a c r m) (h : 10≤m) (u : 4≤j) (v : j≤m-2) :
    duo a c (upon a c (endShape a m (m-1))) (4*a+j) (6*a) =
      upon a c (middle a m j) := by
  have := s.cm; have := s.length; have := s.away
  funext y; apply propext
  unfold duo cut upon endShape middle D
  by_cases p : Physical.Board a c y
  · simp [p]; constructor <;> intro <;> omega
  simp [p]

#print axioms mid
#print axioms peel

end
end Screen.DuoPass

