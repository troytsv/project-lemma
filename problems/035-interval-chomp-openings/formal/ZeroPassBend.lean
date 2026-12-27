import ZeroPassBendLast
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead ZeroRead.Bend

theorem bend (s : Bounds a c k m) (f : Room a c (3*a) P) (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (q2 : P (3*a+2)) (q3 : P (3*a+3)) (mid : ∀ t, m<t → t≤k → P (3*a+t))
    (a0 : ¬P (4*a)) (v : P (4*a+k+m)) (u : ∀ t, P t → 4*a<t → 4*a+k<t ∧ t<5*a)
    (d : hs a P%2=0) (_o : ys a k P%2=1)
    (_g : ∃ j, 4≤j ∧ j≤m ∧ ¬P (3*a+j)) : ¬Loss a c off P := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  have upper (x) (p : P x) (h : 4*a≤x) : 4*a+k<x ∧ x<5*a :=
    u x p (by apply Nat.lt_of_le_of_ne h;intro d;exact a0 (d ▸ p))
  by_cases b : P (3*a+(m-1))
  case neg =>
    apply Bend.last s f q0 q2 mid v _ d
    intro t w l
    have :=upper _ w l
    apply Classical.byContradiction;intro h
    exact b (ZeroRead.below s f w (by unfold D;omega) (by omega))
  intro h
  apply (Interval.recursion.mp h).2
  refine ⟨_,bendLow s f q0 q1 q2 q3 ?_
    (ZeroRead.below s f v (by unfold D;omega) (by omega)) (fun z p l=>(upper z p l).1)⟩
  have ha : CrestPass.hole a P a:=by unfold CrestPass.hole;rw [show 3*a+a=4*a by omega];exact a0
  have t1 : CrestPass.hole a P 1 := q1
  have t (x) (l:m≤x) (r:x<a) : P (3*a+x) := by
    by_cases c : x=m ∨ k<x
    · exact ZeroRead.below s f v (by unfold D;omega) (by omega)
    exact mid x (by omega) (by omega)
  have low : pop (CrestPass.hole a P) 1 4=1:=by
    rw [grow _ (by omega),bit0 (show ¬CrestPass.hole a P 3 from fun h=>h q3),
      grow _ (by omega),bit0 (show ¬CrestPass.hole a P 2 from fun h=>h q2),
      grow _ (by omega),bit1 t1,pop0 (by intros;omega)]
  have high : pop (CrestPass.hole a P) (m-1) a=0 := by
    apply pop0;intro z l r g
    by_cases j : z=m-1
    · exact g (j ▸ b)
    exact g (t _ (by omega) r)
  unfold hs at d
  rw [grow _ (by omega),bit1 ha,Rim.popAdd _ (j:=4) (by omega) (by omega),low,
    Rim.popAdd _ (l:=4) (j:=m-1) (by omega) (by omega),high] at d
  unfold cost;rw [show m-2+1=m-1 by omega];omega

#print axioms bend

end
end Screen.DuoPass.FifthHigh
