import DuoPassShapes
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

set_option maxHeartbeats 900000

def tipMove (a m i x : Nat) :=
  if x=4*a+2 then 5*a-m+i
  else if x<4*a+m then 4*a+m+2
  else if x<5*a then 5*a
  else if x=5*a then 4*a+m
  else 12*a-1-x

theorem tipStep (s : Params a c r m) (u : 4≤i) (v : i≤m-2) (l : 4*a<x)
    (k : tip a i x) : typed a c (tip a i) x (tipMove a m i x) ∧
      clear a c (tip a i) x (tipMove a m i x) := by
  have := s.cm; have := s.length; have := s.away
  unfold tip at k
  unfold typed clear tip D tipMove
  repeat' split
  all_goals constructor
  all_goals first | omega | intros; omega

theorem one (s : Params a c r m) (v : slot m i) (d : 4≤i)
    (t : Lower a c m (upon a c (tip a i)) (tipMove a m i)) :
    Loss a c off (board a c i 1 0 1 (atPt (6*a-1)) (atPt (6*a))) := by
  unfold slot at v
  rw [tipBoard s d v.2.1]
  apply solveFixed s (by omega) (tipClosed s d v.2.1).valid t
  intro x l k
  obtain ⟨f,w⟩ := tipStep s d v.2.1 l k.1
  exact ⟨f.valid s,w.valid⟩

#print axioms one

end
end Screen.DuoPass

