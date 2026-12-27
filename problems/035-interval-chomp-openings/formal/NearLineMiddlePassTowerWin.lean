import NearLineMiddlePassTowerExit
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x : Nat} {P : Board}


theorem quietDown (s : Size a c) (b : Tower a c P) (t : Quiet a c P) (p : P x) :
    (¬cut a c P x (2*a-1) ∨ WideExit a c (cut a c P x)) ∧ ¬Quiet a c (cut a c P x) := by
  have := s.width; have := s.offset
  rcases t with ⟨k,n,u,f⟩|⟨k,v,u,n,f⟩
  · have l : ¬cut a c P x (2*a-1) := fun w=>k w.1
    refine ⟨.inl l,?_⟩
    rintro (⟨_,j,r,w⟩|⟨m,_⟩)
    · by_cases z : x<a
      · have := ground_one z p c;omega
      rcases b.span _ p with y|y|y
      · have := calcB s p (by omega) y;omega
      · exact k (y ▸ p)
      have := calcC s p y.1 y.2;omega
    exact l m
  by_cases z : x<a
  · have d := ground_one z p c
    by_cases j : x=0
    · subst x
      have r : lowB a c (cut a c P 0)=0 := pop0 (by intro y i l q;apply q.2;unfold D;omega)
      have m : cut a c P 0 (2*a-1) := ⟨k,by unfold D;omega⟩
      exact ⟨.inr (.inr (by omega)),by rintro (w|w);exact w.1 m;have := w.2.2.1;omega⟩
    have w : cut a c P x a := survives v (by omega) (by omega)
    refine ⟨.inr (.inl w),?_⟩
    rintro (⟨r,_,l,_⟩|⟨r,_,_,l,_⟩)
    · have t : D a c x (2*a-1) := Classical.byContradiction (fun e=>r ⟨k,e⟩)
      unfold D at t
      have q : lowB a c (cut a c P x)=lowB a c P := by
        apply popEq;intro y i j;exact and_iff_left (by unfold D;omega)
      omega
    have t := r.2;unfold D at t
    have q : bit (cut a c P x) (2*a)=bit P (2*a) := by
      unfold bit;rw [propext (show cut a c P x (2*a) ↔ P (2*a) from and_iff_left (by unfold D;omega))]
    omega
  rcases b.span _ p with y|y|y
  · have d := calcB s p (by omega) y
    have m : cut a c P x (2*a-1) := survives k (by omega) (by omega)
    exact ⟨.inr (.inr (by omega)),by rintro (w|w);exact w.1 m;have := w.2.2.1;omega⟩
  · subst x
    have t : ¬cut a c P (2*a-1) (2*a-1) := fun j=>j.2 (.inl rfl)
    have q : lowB a c (cut a c P (2*a-1))=lowB a c P := cPop (by omega) (by omega)
    exact ⟨.inl t,by rintro (w|w);have := w.2.2.1;omega;exact t w.1⟩
  have d := calcC s p y.1 y.2
  have m : cut a c P x (2*a-1) := survives k (by omega) (by omega)
  refine ⟨.inr (.inl (survives v (by omega) (by omega))),?_⟩
  rintro (w|w)
  · exact w.1 m
  obtain ⟨_,_,_,i,j⟩ := w
  rw [ground_zero (by omega)] at i
  omega

theorem towerWin (s : Size a c) (b : Tower a c P) (t : Quiet a c P) : Loss a c off P := by
  have := s.width; have := s.offset
  induction e : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    refine .all (fun f=>f) ?_
    intro x p
    obtain ⟨v,w⟩ := quietDown s b t p
    have j : Exit a c (cut a c P x) := v.elim
      (fun k=>flatExit s (b.down x) k w) (fun k=>towerExit s (b.down x) k w)
    obtain ⟨y,q,r⟩ := j
    refine .pick q (ih _ ?_ ((b.down x).down y) r rfl)
    exact Nat.lt_trans (dropSize a c q _ (by have := b.span _ q.1;omega))
      (e ▸ dropSize a c p _ (by have := b.span _ p;omega))

#print axioms towerWin
end
end NearPass
