import UpperPassTip
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

theorem Tip.clear (s : Tip a c k m P) (n : ¬P (2*a+k+1)) : rowD a P=0 := by
  have := s.s.arith
  apply pop0
  intro x d e q
  have := s.roof q
  exact n (s.legal.2.2 x q _ (.inr (by omega)) (by unfold D; omega))

theorem Tip.still (s : Tip a c k m P) (l : 2*a+k+1≤x) (w : ¬alarm a k P) :
    ¬alarm a k (cut a c P x) := by
  have := s.s.arith
  rw [(s.take (x:=x) (by omega)).noAlarm,cPop (by omega) (.inr l)]
  exact s.noAlarm.mp w

theorem Tip.remedy (s : Tip a c k m P) (w : ¬alarm a k P)
    (h : midC a k P%2≠0 ∨ rowD a P%2≠0) :
    ∃ x, 2*a+k+1≤x ∧ P x ∧ EvenTip a k (cut a c P x) := by
  have := s.s.arith
  by_cases v : midC a k P%2=0
  · obtain ⟨x,l,r,p⟩ := popPoint (show pop P (3*a) (4*a)≠0 by
      unfold rowD at h; omega)
    have := dPop (a:=a) (c:=c) (by omega) l r p
    refine ⟨x,by omega,p,s.still (by omega) w,?_,?_⟩
    · unfold midC; rw [cPop (by omega) (.inr l)]; exact v
    unfold rowD at *; omega
  obtain ⟨x,l,r,p,q⟩ := popMin (show pop P (2*a+k+1) (3*a)≠0 by unfold midC at v; omega)
  have := dPop (a:=a) (c:=c) (by omega) l r p
  refine ⟨x,l,p,s.still l w,?_,?_⟩
  · unfold midC at *; omega
  rw [(s.take (x:=x) (by omega)).clear (by
    intro t
    exact q _ (by omega) (by have := t.2; unfold D at this; omega) t.1)]

theorem Tip.testAll (s : Tip a c k m P) (f : Pass a c) : Lose a c P ↔ EvenTip a k P := by
  induction e : count P (4*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have := s.s.arith
    have go (x) (p : P x) (l : 2*a+k-1≤x) : Lose a c (cut a c P x) ↔ EvenTip a k (cut a c P x) := by
      have := s.roof p
      exact ih _ (e ▸ dropSize a c p _ (by omega)) (s.take l) rfl
    constructor
    · intro loss
      have na : ¬alarm a k P := fun q => out (s.fire f q) loss
      refine ⟨na,Classical.byContradiction ?_,Classical.byContradiction ?_⟩
      · intro h; obtain ⟨x,l,p,b⟩ := s.remedy na (.inl h)
        exact out (Play.pick p ((go x p (by omega)).mpr b)) loss
      intro h; obtain ⟨x,l,p,b⟩ := s.remedy na (.inr h)
      exact out (Play.pick p ((go x p (by omega)).mpr b)) loss
    rintro ⟨w,v,o⟩
    refine .all s.toBase.safe ?_
    intro x p
    by_cases lo : x<2*a+k-1
    · exact s.external f w p lo
    apply (total (cutBound ..)).resolve_right
    intro bad
    obtain ⟨wa,wy,wz⟩ := (go x p (by omega)).mp bad
    by_cases n : x<2*a+k+1
    · have := s.noAlarm.mp w
      have := (s.take (x:=x) (by omega)).noAlarm.mp wa
      have := dPop (a:=a) (c:=c) (by omega) (show 2*a+k-1≤x by omega) n p
      omega
    by_cases u : x<3*a
    · unfold midC at *
      have := dPop (a:=a) (c:=c) (by omega) (show 2*a+k+1≤x by omega) u p
      omega
    unfold rowD at *
    have := s.roof p
    have := dPop (a:=a) (c:=c) (by omega) (show 3*a≤x by omega) (show x<4*a by omega) p
    omega

#print axioms Tip.testAll

end
end UpperPass
