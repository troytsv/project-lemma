import EdgeFinishL
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem finishX (s : Size a c) (f : Floor a c P) (n : N c P%2=0)
    (o : O a c P%2=0) (pa : P a) (l : 3≤x) (r : x≤c) (p : P x)
    (sub : ∀ i, P i → initial a c i)
    (no : ¬cut a c P x (2*a)) (even : W a c (cut a c P x)%2=0)
    (free : W a c (cut a c P x)≠0 → O a c P≠0) :
    Good a c (duo a c P x 1) := by
  have := s.width; have := s.offset
  have g := f.after s (x:=x) (by unfold pin; omega)
  obtain ⟨b,k⟩ := pin1 s g
  rw [bit1 (survives pa (by omega) (by omega))] at k
  have nn := nStep s l (by omega) p
  have nn' : N c (duo a c P x 1)=N c (cut a c P x) := cPop (by omega) (by omega)
  have oo : O a c (duo a c P x 1)=O a c P :=
    Eq.trans (cPop (by omega) (by omega)) (cPop (by omega) (by omega))
  have ww : W a c (duo a c P x 1)=W a c (cut a c P x) := by
    apply popEq; intro i l' r'
    unfold duo
    exact ⟨And.left,fun h => ⟨h,by unfold D; omega⟩⟩
  apply terminal s
  refine ⟨⟨?_,.inr b,by omega⟩,?_,.inl ⟨.inr (.inl k),by omega⟩,by omega,?_⟩
  · intro i pi
    have ne : i≠2*a := fun eq => no (eq ▸ pi.1)
    have v := sub _ pi.1.1; unfold initial hole at v
    unfold duo cut D at pi
    unfold middle high; omega
  · unfold duo; omega
  rw [ww,oo]; exact free

theorem LR.zed (s : Size a c) (st : Strips a c) (u : LR a c P)
    (l : a≤x) (r : x<a+c+1) (j : x≠a+2) (p : P x) :
    Good a c (duo a c P x (a+2)) := by
  have := s.width; have := s.offset
  have side : edge a P=2 := by unfold edge; rw [bit1 u.neg.1,bit1 u.neg.2.1]
  have q := u.neg.2.2
  have d : ¬D a c x (a+2) := by unfold D; omega
  have nn := cntN s p q d; have oo := cntO s p q d
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at nn oo
  have zz := cntZ (by omega) (by omega) p q d
  have z := u.z; have n := u.n; have o := u.o
  have g : Deck a c (duo a c P x (a+2)) := by
    refine ⟨floorD s u.toFloor (by omega) (by omega) (by omega) (by omega),?_⟩
    intro i pi
    have w := u.zone _ pi.1.1; unfold plain at w; unfold duo cut D at pi; omega
  have b := (u.shut.after s x).after s (a+2)
  by_cases k : x<a+2
  · rw [ite_eq_right (by omega),ite_eq_left (by omega)] at zz
    apply st.three (P:=duo a c P x (a+2)) b g (by omega) (by omega) _ (by omega)
    have w := lessEdge s ⟨l,k⟩ p
    unfold duo
    rw [sameEdge s (by omega) (by unfold rim; omega)]; omega
  rw [ite_eq_left (by omega),ite_eq_left (by omega)] at zz
  apply st.five (P:=duo a c P x (a+2)) b g (by omega) (by omega) _ (by omega)
  unfold duo
  rw [sameEdge s (by omega) (by unfold rim; omega),sameEdge s (by omega) (by unfold rim; omega),side]

theorem lGood (s : Size a c) (st : Strips a c) (h : LR a c P) : Good a c P := by
  have := s.width; have := s.offset; have := s.even
  have b : bounded P := ⟨2*a+c,fun i p => by have m := h.zone _ p; unfold plain at m; omega⟩
  apply strategy _ _ b h
  intro Q u
  refine ⟨safeN s u.toFloor u.n,?_⟩
  intro x p
  by_cases m : mark a c (cut a c Q x)
  · exact .inl m
  obtain ⟨l,k⟩ := must s u.toFloor u.n (bit1 u.neg.2.2) p m
  have g := u.zone _ p; unfold plain at g
  by_cases r : x≤c
  · have ww : W a c (cut a c Q x)=0 := by
      apply pop0; intro i v w h
      have m := u.zone _ h.1; unfold plain at m; omega
    apply solved u.toFloor.three.2.1 (by unfold D; omega)
    apply finishX s u.toFloor u.n u.o u.neg.1 l r p _ _ (by omega) (by omega)
    · intro i pi; have m := u.zone _ pi; unfold plain at m; unfold initial hole; omega
    intro pi; have m := u.zone _ pi.1; unfold plain at m; omega
  by_cases j : x<a
  · exact u.pairL s ⟨by omega,by omega⟩ p
  by_cases t : x<a+c+1
  · by_cases y : x=a+2
    · subst x
      apply solved u.neg.1 (by unfold D; omega)
      rw [swapped]; exact u.zed s st (by omega) (by omega) (by omega) u.neg.1
    exact solved u.neg.2.2 (by unfold D; omega) (u.zed s st (by omega) t y p)
  exact u.pairH s (block ⟨by omega,by omega⟩ (by omega)) p

#print axioms lGood

end
end Rim.EdgeFinish
