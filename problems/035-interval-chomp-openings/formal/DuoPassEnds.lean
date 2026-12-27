import DuoPassMid
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

set_option maxHeartbeats 2500000

def endMove (a m i x : Nat) :=
  if x=4*a+1 then 5*a-2
  else if x=4*a+3 ∧ i=m-1 then 5*a-m+2
  else if x<4*a+i then (if i=m-2 then 5*a-1 else 6*a)
  else if x=5*a-m+2 then 4*a-1
  else if x=5*a-1 ∧ i=m-2 then 4*a+3
  else if x<5*a then 5*a
  else if x=5*a then 4*a+m
  else if x=5*a+1 then 3*a+2
  else if x<6*a then 4*a
  else 12*a+1-x

theorem endStep (s : Params a c r m) (h : 10≤m) (e : i=m-1 ∨ i=m-2) (l : 4*a<x)
    (k : endShape a m i x) : typed a c (endShape a m i) x (endMove a m i x) ∧
      (clear a c (endShape a m i) x (endMove a m i x) ∨
      (i=m-1 ∧ 4*a+4≤x ∧ x≤4*a+(m-2) ∧ endMove a m i x=6*a)) := by
  have := s.cm; have := s.length; have := s.away
  unfold endShape at k
  unfold typed endShape D endMove
  repeat' split
  all_goals constructor
  all_goals first | (left; unfold clear D; intros; omega) | omega

theorem edge (s : Params a c r m) (h : 10≤m) (e : i=m-1 ∨ i=m-2)
    (t : Lower a c m (upon a c (endShape a m i)) (endMove a m i))
    (q : ∀ j, 4≤j → j≤m-2 → Lower a c m (upon a c (middle a m j)) (midMove a m j)) :
    Loss a c off (board a c 2 i 0 2 (atPt (6*a+i-m)) (both a)) := by
  rw [endBoard s h e]
  apply solve s (by omega) (endClosed s h e).valid t
  intro x l k
  obtain ⟨f,w⟩ := endStep s h e l k.1
  refine ⟨f.valid s,?_⟩
  rcases w with w|⟨rfl,u,v,b⟩
  · exact .inl w.valid
  right
  rw [b,show x=4*a+(x-4*a) by omega,peel s h (by omega) (by omega)]
  exact mid s h (by omega) (by omega) (q _ (by omega) (by omega))

#print axioms edge

end
end Screen.DuoPass

