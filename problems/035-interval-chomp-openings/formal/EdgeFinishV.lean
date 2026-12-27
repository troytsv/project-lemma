import EdgeFinishW
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem vLow (s : Size a c) (st : Strips a c) (u : Hub a c P) (_t : toe a P=0)
    (hi : ∀ i, P i → i<2*a) (z : Z a c P%2=1) (k : notch a c P)
    (l : 3≤x) (r : x<a+4-2*c) (p : P x)
    (h : ¬mark a c (cut a c P x)) : Won a c (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨n,o⟩ := u.no s
  by_cases m : x≤c
  · have zz := mustZ s u.toFloor n l m p h
    have j : x<c := by
      by_cases d : x=c
      · subst x
        have q := (k (a+c) (by omega) (by omega)).mpr (by omega)
        have w : Z a c (cut a c P c)+1=Z a c P := by
          apply popDrop (by omega) (by omega) q
          intro i l' r'; unfold cut; apply and_congr_right; intro _
          unfold D; omega
        omega
      omega
    have q := u.all c (by omega)
    have d : ¬D a c x c := by unfold D; omega
    have nn := cntN s p q d; have oo := cntO s p q d
    rw [ite_eq_left (by omega),ite_eq_left (by omega)] at nn
    rw [ite_eq_right (by omega),ite_eq_right (by omega)] at oo
    have vv : Z a c (duo a c P x c) = Z a c (cut a c P x) := by
      apply popEq
      intro i l' r'
      unfold duo cut D; constructor
      · exact And.left
      intro g; exact ⟨g,by omega⟩
    have ee := (sameHeads (P:=P) (x:=x) (y:=c) s l (by omega) (by omega) (by omega)).1
    rw [u.side] at ee
    refine .pick ⟨q,d⟩ (st.three (P:=duo a c P x c) ((u.shut.after s x).after s _)
      ⟨floorD s u.toFloor l (by omega) (by omega) (by omega),?_⟩ (by omega) (by omega)
      ee (by omega))
    intro i pi
    have v := hi _ pi.1.1; have w := u.lim _ pi.1.1; unfold plain at w; unfold duo cut D at pi; omega
  obtain ⟨y,j,q,dy⟩ : ∃ y, low a c y ∧ P y ∧ x≠y ∧ (x=c+1 ∨ y=c+1) := by
    by_cases v : x=c+1
    · exact ⟨c+2,⟨by omega,by omega⟩,u.all _ (by omega),by omega,.inl v⟩
    exact ⟨c+1,⟨by omega,by omega⟩,u.all _ (by omega),by omega,.inr rfl⟩
  unfold low at j
  have d : ¬D a c x y := by unfold D; omega
  have nn := cntN s p q d; have oo := cntO s p q d
  have zz := cntZ (by omega) (by omega) p q d
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at nn zz
  rw [ite_eq_left (by omega),ite_eq_left (by omega)] at oo
  have ee := (sameHeads (P:=P) (x:=x) (y:=y) s l (by omega) (by omega) (by omega)).1
  rw [u.side] at ee
  refine .pick ⟨q,d⟩ (st.three (P:=duo a c P x y) ((u.shut.after s x).after s _)
    ⟨floorD s u.toFloor l (by omega) (by omega) (by omega),?_⟩ (by omega) (by omega) ee (by omega))
  intro i pi
  have v := hi _ pi.1.1; have w := u.lim _ pi.1.1; unfold plain at w; unfold duo cut D at pi; omega

theorem vQ (s : Size a c) (e : BaseSupport a c) (u : Hub a c P) (t : toe a P=0)
    (z : Z a c P%2=1) (l : a-3≤x) (r : x<a) (p : P x)
    (h : ¬mark a c (cut a c P x)) : Won a c (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨n,o⟩ := u.no s
  have q := u.all (c+1) (by omega)
  have d : ¬D a c x (c+1) := by unfold D; omega
  have nn := cntN s p q d; have oo := cntO s p q d
  have zz := cntZ (by omega) (by omega) p q d
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at nn zz
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at oo
  refine .pick ⟨q,d⟩ (e.qOdd (P:=duo a c P x (c+1)) ((u.shut.after s x).after s _) ?_
    ?_ ?_ (by omega) (by omega) (by omega))
  · intro i pi
    have w := u.lim _ pi.1.1; unfold plain at w ⊢; unfold duo cut D at pi; omega
  · unfold duo
    rw [frontEq s (by omega),frontEq s (by omega),(front7 _).mpr u.toFloor.three]
  unfold duo
  rw [backEq s (by omega) (by omega)]
  have m : Five.small (front (cut a c P x)) (back a (cut a c P x)) :=
    Classical.byContradiction (fun v => h (.inl v))
  rw [frontEq s (by omega),(front7 _).mpr u.toFloor.three] at m
  let j := x-(a-3)
  have sm : j<3 := by unfold j; omega
  have eq : a-3+j=x := by unfold j; omega
  have g := eraseOne (P:=P) s j (by omega) (eq.symm ▸ p)
  rw [eq] at g
  rw [g,u.toFloor.mask s,t] at m ⊢
  have v := u.side; unfold edge at v
  have k : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases bit01 P a with b|b <;> rcases bit01 P (a+1) with y|y <;> try omega
  all_goals rcases k with k|k|k <;> rw [k,b,y] at m ⊢ <;>
    first | decide | exact False.elim ((by decide : ¬Five.small 7 _) m)

theorem vGood (s : Size a c) (st : Strips a c) (e : BaseSupport a c) (u : Hub a c P)
    (t : toe a P=0) (hi : ∀ i, P i → i<2*a) (k : notch a c P)
    (v : pop P (a+c+2) (2*a)%2=1) : Good a c P := by
  have := s.width; have := s.offset; have := s.even
  have z : Z a c P%2=1 := by have := notchZ s k; omega
  have n := (u.no s).1
  apply Play.all (safeN s u.toFloor n)
  intro x p
  by_cases h : mark a c (cut a c P x)
  · exact .exit h
  have l := restrictX s u.toFloor n p h
  have m := u.lim _ p; unfold plain at m
  by_cases j : x<a-3
  · exact vLow s st u t hi z k l (by omega) p h
  by_cases g : x<a
  · exact vQ s e u t z (by omega) g p h
  by_cases r : a+c+1≤x
  · exact winReply (u.replyHigh s e hi z v r p)
  by_cases y : a+2≤x
  · exact .pick (survives (u.all (c+1) (by omega)) (by omega) (by omega))
      (u.dropZ s e z ⟨y,by omega⟩ p (.inr t))
  have d : ¬D a c x (a+c+1) := by unfold D; omega
  have ee := dropHeads (P:=P) (x:=a+c+1) s (by omega) (by omega) ⟨by omega,by omega⟩ p
  rw [swapped,u.side] at ee
  have eq : ∀ i, i<2*a → (duo a c P x (a+c+1) i ↔ P i ∧ x≠i ∧ i≠a+c+1) := by
    intro i b; rw [duo_eq]; apply and_congr_right; intro _; unfold Gone D; omega
  refine .pick ⟨u.topB,d⟩ (e.narrow (P:=duo a c P x (a+c+1)) ((u.shut.after s _).after s _)
    (floorD s u.toFloor l (by omega) (by omega) (by omega))
    (fun i b => (eq _ (by omega)).mpr ⟨u.all _ b,by omega,by omega⟩) ?_ (by omega) (by omega) ?_ ?_)
  · intro i pi
    have w := u.lim _ pi.1.1; have := hi _ pi.1.1
    unfold plain at w ⊢; unfold duo cut D at pi; omega
  · intro i b j; rw [eq i (by omega),k i b j]; omega
  rw [show pop (duo a c P x (a+c+1)) (a+c+2) (2*a)=pop P (a+c+2) (2*a) from
    popEq (by intro i b j; rw [eq i j]; exact and_iff_left (by omega))]
  exact v

#print axioms vGood

end
end Rim.EdgeFinish
