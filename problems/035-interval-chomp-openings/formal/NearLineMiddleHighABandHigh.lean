import NearLineMiddleHighABandState
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

namespace Mid
theorem State.lastEven (s : Size a c) (u : State a c j P)
    (l : a+(c-2)≤x) (r : x<2*a-1) (p : P x) (e : T a (cut a c P x) a%2=0) :
    Rail a c (duo a c P x (2*a-1)) := by
  have := s.offset; have := s.width; have := s.even; have := u.hi
  have d : ∀ z, 2*a≤z → z<2*a+(c-2) → duo a c P x (2*a-1) z := by
    intro z i t
    exact (prefixC s (by omega) (by omega) (by omega) (by omega) i (by unfold k at *;omega)).mpr
      ⟨u.row z i t,by omega⟩
  have b := duoCount (a:=a) p (u.last s) (by omega) (show a≤x by omega) (show x<2*a by omega)
    (by omega) (by omega) (by omega) c
  have w := u.bEven; unfold above at w
  refine ⟨duoFrame u.frame (by omega) (by omega),fun z t => by have := u.vanish s t; omega,
    ?_,?_,fun t=>t.2 (.inl rfl),by unfold above;omega,?_,fun _ _ _ => d _ (by omega) (by omega)⟩
  · intro z i t h
    rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega)]
    exact iff_of_true (u.left _ i t) (u.left _ (by omega) (by omega))
  · intro z i t h; exact iff_of_true (d _ i t) (d _ (by omega) (by omega))
  have g : T a (duo a c P x (2*a-1)) a=T a (cut a c P x) a := by
    apply popEq; intro z i t
    refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
    have := u.zone z h.1; unfold D k at *; omega
  rw [g]; exact e

theorem State.lastOdd (s : Size a c) (u : State a c j P)
    (l : a+(c-2)≤x) (r : x<2*a-1) (e : T a (cut a c P x) a%2≠0) :
    a+(c-2)<x ∧ x<a+j ∧ P (a+(c-2)) := by
  have := s.offset; have := s.width; have := s.even; have := u.hi
  have m : a+(c-2)<x := by
    by_cases w : x=a+(c-2)
    · have d : T a (cut a c P x) a=c-2 := by
        unfold T
        rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull (by
          intro z i t;exact survives (u.row _ i t) (by omega) (by omega)),
          pop0 (l:=2*a+(c-2)) (by
            intro z i t p; have := u.zone z p.1; exact p.2 (by unfold D k at *;omega))]
        omega
      omega
    omega
  have n : x<a+j := by
    by_cases w : x<a+j
    · exact w
    have d : T a (cut a c P x) a=T a P a := by
      apply popEq; intro z i t; refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      have := u.zone z h; unfold D;omega
    exact False.elim (e (d.symm ▸ u.cEven))
  refine ⟨m,n,?_⟩
  apply Classical.byContradiction; intro no
  have d : T a (cut a c P x) a=T a P a := by
    apply popEq; intro z i t; refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    intro v; apply no
    have := u.zone z h
    exact u.frame.field.2.2 _ h _ (.inr (by omega)) (by unfold D k at *; omega)
  exact e (d.symm ▸ u.cEven)

theorem State.restore (s : Size a c) (u : State a c j P) (l : a+(c-2)<x) (r : x<a+j)
    (p : P x) (q : P (a+(c-2))) : State a c (c-2) (duo a c P x (a+(c-2))) := by
  have := s.offset; have := s.width; have := s.even; have := u.hi
  have b := duoCount (a:=a) p q (by omega) (show a≤x by omega) (show x<2*a by unfold k at *;omega)
    (by omega) (by omega) (by omega) c
  have w := u.bEven; unfold above at w
  have d : ∀ z, 2*a≤z → z<2*a+(c-2) → duo a c P x (a+(c-2)) z := by
    intro z i t
    exact (prefixC s (by omega) (by unfold k at *;omega) (by omega) (by omega) i (by unfold k at *;omega)).mpr
      ⟨u.row z i t,by omega⟩
  have v : ∀ z, duo a c P x (a+(c-2)) z →
      z<2*a+(c-2) ∨ 3*a+((c-2)-(c-1))≤z ∧ z<3*a+(c-2) := by
    intro z h; have := u.zone _ h.1.1; have := h.2; unfold D k at *;omega
  refine ⟨duoFrame u.frame (by omega) (by omega),by omega,by unfold k;omega,v,?_,?_,d,by unfold above;omega,?_,?_,?_⟩
  · intro z i t; exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.left _ i t)
  · intro z i t; exact (duoSame (by omega) (by omega) (by omega) (by unfold k at *;omega)).mpr (u.right _ i t)
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull d,
      pop0 (by intro z i t h;have := v z h;omega)]
    omega
  · have g : pop (duo a c P x (a+(c-2))) (3*a) (3*a+(c-2))=pop P (3*a) (3*a+(c-2)) := by
      apply popEq; intro z i t; rw [duoEq];apply and_iff_left_of_imp;intro h
      have := u.zone z h;unfold D k at *;omega
    rw [g];exact u.start
  rw [pop0 (by intro z i t;omega)]
end Mid
end
end NearPass.Band
