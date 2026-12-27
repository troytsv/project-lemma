import EdgeFinishHub
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem winReply {P : Board} (h : Return a c (fun _ => False) P) :
    Won a c P := by
  rcases h with k|⟨x,p,d|d⟩
  · exact .exit k
  · contradiction
  exact .pick p d

theorem wGood (s : Size a c) (e : Support a c) (u : Hub a c P)
    (va : ¬P a) (vb : P (a+1)) (t : toe a P=1) (z : Z a c P%2=1)
    (hi : ∀ i, P i → i<2*a) (w : ∀ i, a+c+2≤i → i<2*a → P i) : Good a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  obtain ⟨n,o⟩ := u.no s
  apply Play.all (safeN s u.toFloor n)
  intro x p
  by_cases h : mark a c (cut a c P x)
  · exact .exit h
  obtain ⟨l,g⟩ := must s u.toFloor n t p h
  have m := u.lim _ p; unfold plain at m
  by_cases lowX : x<a
  · exact winReply (u.replyLow s t l (by omega) p h)
  by_cases highX : a+c+1≤x
  · have sz : pop P (a+c+2) (2*a)=2*a-(a+c+2) := popfull w
    exact winReply (u.replyHigh s e.toBaseSupport hi z (by omega) highX p)
  have ne : x≠a := fun d => va (d ▸ p)
  have q := u.all (c+1) (by omega)
  by_cases j : x=a+1
  · subst x
    have d : ¬D a c (a+1) (c+1) := by unfold D; omega
    refine .pick ⟨q,d⟩ ?_
    have nn := cntN s p q d; have oo := cntO s p q d
    have zz := cntZ (by omega) (by omega) p q d
    rw [ite_eq_right (by omega),ite_eq_right (by omega)] at nn
    rw [ite_eq_right (by omega),ite_eq_left (by omega)] at oo
    rw [ite_eq_right (by omega),ite_eq_right (by omega)] at zz
    have side := u.side
    have heads := dropHeads (P:=P) (x:=c+1) s (by omega) (by omega) ⟨by omega,by omega⟩ vb
    rw [swapped] at heads
    apply e.emptyToe (P:=duo a c P (a+1) (c+1)) ((u.shut.after s _).after s _)
      _ (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨floorD s u.toFloor (by omega) (by omega) (by omega) (by omega),?_⟩
    intro i pi
    have r := u.lim _ pi.1.1; unfold plain at r; unfold duo cut D at pi; omega
  by_cases j : x=a+2
  · exact .pick (survives q (by omega) (by omega)) (u.dropZ s e.toBaseSupport z
      ⟨by omega,by omega⟩ p (.inl j))
  obtain ⟨b,f,g',_,r,d⟩ := u.highPair s (by omega) (by omega) (by omega) p u.topB
  have zz := cntZ (by omega) (by omega) p u.topB d
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at zz
  have tt := (sameHeads (P:=P) (x:=x) (y:=a+c+1) s (by omega) (by omega) (by omega) (by omega)).2
  refine .pick ⟨u.topB,d⟩ (e.leftGap (P:=duo a c P x (a+c+1)) b f g' ?_ (fun k => va k.1.1)
    ((r _ (by omega)).mpr ⟨vb,by omega,by omega⟩) (by omega) (by omega)
    (fun i l' m' => (r _ (by omega)).mpr ⟨w i l' m',by omega,by omega⟩))
  intro i pi
  have v := hi _ pi.1.1
  have k := u.lim _ pi.1.1; unfold plain at k ⊢; unfold duo cut D at pi; omega

#print axioms wGood

end
end Rim.EdgeFinish
