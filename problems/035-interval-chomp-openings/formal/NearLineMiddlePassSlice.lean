import NearLineMiddlePassCrop
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def LowParity (a c t : Nat) (P : Board) := pop P (3*a+(t-(c-1))) (3*a+(c-2))

theorem Core.before (s : Size a c) (f : Core a c i P)
    (l : 2*a≤z) (r : z<2*a+2*(c-1)) : P z := by
  have := s.width;have := s.offset;have := f.long s
  exact (f.fullC _ l (by omega)).mpr (by omega)

theorem Core.shortC (s : Size a c) (f : Core a c i P)
    (l : c-2≤t) (r : t<(c-2)+(c-1)) (p : t=c-2 → ¬P (3*a-1)) :
    T a (trial a c P t) a=t := by
  have := s.width;have := s.offset
  unfold T
  rw [Gap.add _ (j:=2*a+t) (by omega) (by omega),
    popfull (P:=trial a c P t) (r:=2*a+t) (fun _ j v=>survives (f.before s j (by omega)) (by omega) (by omega)),
    pop0 (l:=2*a+t) (by
      intro z j h g
      have := g.2;unfold D at this
      exact p (by omega) ((show z=3*a-1 by omega) ▸ g.1))]
  omega

theorem Core.stepD (s : Size a c) (f : Core a c i P)
    (l : c-2≤t) (r : t<(c-2)+(c-1)) (e : t%2=0)
    (p : t=c-2 → ¬P (3*a-1))
    (m : t-(c-1)≤x) (n : x<t) (q : P (3*a+x))
    (u : (x<c-2 ∧ LowParity a c t P%2=1 ∧ (t=c-2 ∨ P (3*a+(c-2)))) ∨
         (x=c-1 ∧ LowParity a c t P%2=0 ∧ ¬P (3*a+(c-2)))) :
    pair a c P (a+t) (3*a+x) := by
  have := s.width;have := s.offset;have := s.even
  have := f.long s
  let R := trial a c P t
  let Q := finish a c P t (3*a+x)
  have j : R (3*a+x) := ⟨q,by unfold D;omega⟩
  refine reverseB s (by omega) (by omega) (by omega)
    (f.fullB _ (by omega) (by omega)) q j.2 ?_
  apply (common s).mid (P:=Q) (j:=t) (duoFrame f.toFrame (by omega) (by omega)) l (by unfold k;omega)
  · intro z w;unfold Q finish
    rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
  · intro z h
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.before s (by omega) (by omega))
  · intro z v
    have := v.1.2;unfold D at this
    have : t=c-2 → z≠3*a-1 := fun b g=>p b (g ▸ v.1.1)
    omega
  · have y : T a Q a=T a R a := cPop (by omega) (by omega)
    rw [y];exact (f.shortC s l r p).symm ▸ e
  · have w : pop R (3*a) (3*a+(c-2))=LowParity a c t P := by
      rw [Gap.add _ (j:=3*a+(t-(c-1))) (by omega) (by omega),pop0 (l:=3*a) (by
        intro z d h w;have := w.2;unfold D at this;omega),Nat.zero_add]
      exact popEq (fun _ _ _ => ⟨And.left,fun g=>⟨g,by unfold D;omega⟩⟩)
    rcases u with ⟨g,b,_⟩|⟨g,b,_⟩
    · have := dPop (l:=3*a) (r:=3*a+(c-2)) (c:=c) (a:=a) (by omega) (by omega) (by omega) j
      change pop (cut a c R (3*a+x)) _ _%2=0;omega
    change pop (cut a c R (3*a+x)) _ _%2=0
    rw [cPop (by omega) (by omega),w];exact b
  have d : ∀ z, 3*a+(c-1)≤z → z<3*a+t → R z := by
    intro z b h;exact ⟨f.fullD _ b (by omega) (by omega),by unfold D;omega⟩
  rcases u with ⟨g,b,o⟩|⟨g,b,o⟩
  · rw [popfull (by
      intro z h y;refine survives ?_ (by omega) (by omega)
      by_cases k : z=3*a+(c-2)
      · subst z;exact ⟨o.resolve_left (by omega),by unfold D;omega⟩
      exact d z (by omega) y)]
    omega
  have cnt := dPop (a:=a) (c:=c) (l:=3*a+(c-2)) (r:=3*a+t) (by omega) (by omega) (by omega) j
  rw [Gap.add R (j:=3*a+(c-1)) (by omega) (by omega),pop0 (r:=3*a+(c-1)) (by
    intro z b w p; exact o ((show z=3*a+(c-2) by omega) ▸ p.1)),popfull d] at cnt
  change pop (cut a c R (3*a+x)) _ _%2=0;omega

#print axioms Core.stepD

end
end NearPass.Fold
