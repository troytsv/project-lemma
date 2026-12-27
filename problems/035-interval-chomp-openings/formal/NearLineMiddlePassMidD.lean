import NearLineMiddlePassRaised
namespace NearPass.Table
open Interval NearRim Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name
variable {n : Name}

theorem State.byD (s : Size a c) (v : State a c n P) (l : 0<i) (r : i<c-2)
    (g : (flags n).x=false) :
    pair a c P (a+(c-2)) (3*a+i) := by
  have := s.width;have := s.offset;have := s.even
  let y := a+(c-2)
  let z := 3*a+i
  let R := duo a c P y z
  have o : (flags n).o=false := by cases n <;> first | rfl | contradiction
  have no : ¬P (3*a) := fun p=>Bool.false_ne_true (o ▸ v.pin.2.2.2.1.mp p)
  have nx : ¬P (3*a-1) := fun p=>Bool.false_ne_true (g ▸ v.pin.2.2.1.mp p)
  have p : P y := v.prefixC _ (by unfold y;omega) (by unfold y;omega)
  have q : P z := v.prefixD _ (by unfold z;omega) (by unfold z;omega) (by unfold z;omega)
  have low : ∀ u, 2*a≤u → u<2*a+(c-2) → R u := by
    unfold R y z
    exact fun _ j t=>⟨⟨v.prefixC _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have span : ∀ u, R u → u<2*a+(c-2) ∨ 3*a<u ∧ u<3*a+(c-2) := by
    intro u t
    have m : u≠3*a-1 := fun e => nx (e ▸ t.1.1)
    have h : u≠3*a := fun e => no (e ▸ t.1.1)
    have := t.1.2
    unfold D y at this;omega
  apply reverseB s (by omega) (by omega) (by omega) p q (by unfold D y z;omega)
  refine (common s).mid (P:=R) (duoFrame v.toFrame (by unfold y;omega) (by unfold z;omega))
    (Nat.le_refl _) (by unfold k;omega) ?_ (fun _ j=>low _ (by omega) (by omega))
    (by intro w h;have := span w h;omega) ?_ ?_ ?_
  · intro u j
    unfold R y z
    rw [duoBefore (by omega) (by omega)]
    exact ⟨by omega,fun h=>⟨v.prefixC _ (by omega) (by omega),by omega⟩⟩
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull low,
      pop0 (l:=2*a+(c-2)) (by intro w j t p;have := span _ p;omega)]
    omega
  · have cnt : pop R (3*a+1) (3*a+(c-2))+1=3*a+(c-2)-(3*a+1) := by
      apply cutCount (x:=z) (by unfold z;omega) (by unfold z;omega)
      intro u j t
      unfold R y z
      rw [duoEq,and_iff_right (v.prefixD _ (by omega) (by omega) (by omega))]
      unfold D;omega
    rw [Gap.add _ (j:=3*a+1) (by omega) (by omega),
      pop0 (l:=3*a) (r:=3*a+1) (by intro w j t p;have := span _ p;omega)]
    omega
  rw [pop0 (by intro _ j t;omega)]

theorem State.d (s : Size a c) (v : State a c n P) (l : 0<i) (r : i<a-3)
    (e : i≠c-2) : ¬goodAt a c off P (3*a+i) := by
  have := s.width;have := s.offset; have := s.odd;have := s.even
  by_cases t : i<c-2
  · by_cases b : n=n1
    · subst n; exact refute (v.byD s l t rfl).2
    obtain ⟨_,h⟩ := (v.zone b).dReply s (common s).mid (common s).pt l r e
    exact refute h.2
  have f : Zone a c (fill a c P) := v.lower s
  by_cases j : i<2*(c-1)
  · have p := f.dPair s (common s).mid (common s).pt (j:=2*(c-1)) (x:=i)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact onFilled (y:=a+2*(c-1)) (by unfold D;omega) ⟨p.2,p.1⟩ (by omega)
  have p := f.dPair s (common s).mid (common s).pt (j:=i+2-i%2) (x:=i)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact onFilled (y:=a+(i+2-i%2)) (by unfold D;omega) ⟨p.2,p.1⟩ (by omega)

#print axioms State.d

end
end NearPass.Table
