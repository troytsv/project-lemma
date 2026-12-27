import EdgePassOdd
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

variable {i j : Nat}

theorem toeAp (s : Size a c) (u : Odd a c i j P) :
    Good a c (duo a c P (a+2) (c+1)) := by
  have := s.width; have := s.offset
  have d := u.shut (c+1) _ (.inl (by omega)) u.j0 (by unfold D; omega)
  have p := onToe u.t
  refine u.toFrame.returnB s (by omega) (by omega) p ⟨by omega,by omega⟩
    (survives d (by omega) (by omega)) ?_
  intro y h
  rcases u.zone y h.1.1 with m|m|m
  · exact m
  · unfold Jay at m; exact False.elim (h.2 (by unfold D; omega))
  unfold High at m; exact False.elim (h.1.2 (by unfold D; omega))

theorem odd (s : Size a c) (u : Odd a c i j P) : Good a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  apply strategy (Mode a c i) _ (show bounded P from ⟨3*a,by
    intro x p; have t:=u.zone x p; unfold plain Jay High at t; omega⟩) ⟨j,u⟩
  rintro Q ⟨k,v⟩
  obtain ⟨lo,mid,hi,b,oi,oj⟩ := v.idx
  refine ⟨v.toFrame.safe s,?_⟩
  intro x p
  by_cases m : pin a x
  · exact v.toFrame.pinExit s p m
  unfold pin at m
  rcases v.zone x p with z|z|z
  · unfold plain at z
    by_cases l : x<c+1
    · exact v.toLayer.answerA s (by omega) l p
    by_cases e : x=c+1
    · subst x; apply solved (onToe v.t) (by unfold D; omega)
      rw [swapped]; exact toeAp s v
    by_cases e' : x=c+2
    · subst x; apply v.toLayer.answerO s ⟨by omega,by omega⟩ p; rw [jayClear s (by omega)]
    by_cases d : x<i
    · apply mainPlay s v _ p
      exact extend (fun _ _ h => .inl h) (block (show c+3≤x ∧ x<i by omega) (by omega))
    by_cases r : x<a+4-2*c
    · have g : x≠i := by intro q; subst x; exact v.miss p
      exact oddL s v (by omega) r p
    by_cases g : x<a+2+k-c
    · apply v.toLayer.answerB s (by omega) (by omega) p
      apply pop0; intro y l' r' q
      have := v.hmin _ ⟨l',r'⟩ q.1
      exact q.2 (by unfold D; omega)
    apply mainPlay s v _ p
    exact extend (fun _ _ h => .inr (.inr (.inl h))) (block
      (show a+2+k-c≤x ∧ x<a+c+1 by omega) (by omega))
  · have h := v.jmax _ z p
    unfold Jay at z
    by_cases l : x=a+c+2
    · subst x; exact solved v.h0 (by unfold D; omega) (oddBridge s v)
    apply mainPlay s v _ p
    exact extend (fun _ _ d => .inr (.inl d)) (block (show a+c+3≤x ∧ x<a+i by omega) (by omega))
  have h := v.hmin _ z p
  unfold High at z
  by_cases l : x=2*a+1+k-c
  · subst x; apply solved v.j0 (by unfold D; omega); rw [swapped]; exact oddBridge s v
  apply mainPlay s v _ p
  exact extend (fun _ _ d => .inr (.inr (.inr d)))
    (block (show 2*a+2+k-c≤x ∧ x<2*a+c+1 by omega) (by omega))

#print axioms odd
end
end EdgePass
