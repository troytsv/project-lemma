import NearLineMiddleFlexCTallEnd
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Tall
open Anchor.Reserve Switch
variable {u v q d : Nat}

theorem Last.domino (s : Size a c) (h : Last a c t P)
    (l : c-4≤u) (v : u<c-2) (p : P (3*a+u)) (r : Trace P (3*a) (3*a+u) 3)
    (m : ∀ z,3*a+u<z → z<3*a+(c-2) → ¬P z)
    (b : j<u) (w : P (3*a+j))
    (ih : ∀ Q, weight a c Q<weight a c P → Last a c t Q → End3 a c Q → Loss a c off Q) :
    Quiet a c P (3*a+j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨y,d,z,e,f,o,g⟩:=r.partner (by omega) (by omega) w
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d
  let Q:=duo a c P (3*a+i) (3*a+(i+1))
  rw [Nat.add_assoc] at f
  have first := dPop (c:=c) (a:=a) (l:=3*a) (r:=3*a+(c-2))
    (by omega) (by omega) (by omega) e
  have sec : cut a c P (3*a+i) (3*a+(i+1)) := ⟨f,by unfold D;omega⟩
  have second := dPop (c:=c) (a:=a) (l:=3*a) (r:=3*a+(c-2)) (by omega) (by omega) (by omega) sec
  have qr : Trace Q (3*a) (3*a+u) 3 := by
    apply g;intro y l k;unfold Q;rw [duoEq];unfold D;exact and_congr_right (fun _=>by omega)
  have loss :=ih Q (by unfold weight Q duo;omega)
    ((h.step s (by omega : i<c-2)).step s (by omega))
    ⟨u,l,v,⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩,qr,fun z d t p=>m z d t p.1.1⟩
  have win:=both e f (by omega) (by omega) (by omega) loss
  rcases o with o|o
  · rw [o];exact refute win.1
  rw [o,Nat.add_assoc];exact refute win.2

theorem endLaw (s : Size a c) (fl : FlankLaw a c) (dl : DryLaw a c)
    (rl : RunLaw a c) (cl : CanLaw a c) (h : Last a c t P) (e : End3 a c P) :
    Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  induction w : weight a c P using Nat.strongRecOn generalizing P with
  | ind v ih =>
    have both := h.nonD s fl e
    have n:=(finalOdd s e).2
    have near : ∀ i,i<c-2 → Quiet a c P (2*a+i) := fun _ u=>h.near s e u
    obtain ⟨u,l,b,p,r,m⟩:=e
    refine assemble s fl h.toFlex h.blank n (fun t j h' d=>rl h.toCore j h' d ⟨_,by omega,r⟩)
      (fun q=>False.elim (q h.last)) near ?_ (refute both.1) ?_ ?_
    · intro g;exact refute both.2 ((h.early.mp g.1).symm ▸ g)
    · intro g;exact refute both.2 ((h.late.mp g.1).symm ▸ g)
    intro j d g
    by_cases y : j=u
    · subst j;exact h.crown s fl dl rl cl l b r m
    have j' : j<u := Nat.lt_of_not_ge (fun q=>m _ (by omega) (by omega) g)
    exact h.domino s l b p r m j' g (fun Q k f e=>ih _ (by omega) f e rfl)

end Tall

theorem tall (s : Size a c) (fl : FlankLaw a c) (dl : DryLaw a c)
    (rl : RunLaw a c) (cl : CanLaw a c) : Tall a c := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  refine ⟨fun f t n=>Tall.fourLaw s fl dl rl cl f t n,?_,?_⟩
  · intro P f z y x n e
    exact Tall.endLaw s fl dl rl cl (t:=3*a-2)
      ⟨f,z,x,.inl rfl,iff_of_true y rfl,iff_of_false n (by omega)⟩ e
  intro P f z y x p e
  exact Tall.endLaw s fl dl rl cl (t:=4*a-5)
    ⟨f,z,x,.inr rfl,iff_of_false y (by omega),iff_of_true p rfl⟩ e

#print axioms Tall.endLaw
#print axioms tall
end
end NearPass.Index
