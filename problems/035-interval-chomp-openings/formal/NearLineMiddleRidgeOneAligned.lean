import NearLineMiddleRidgeOneLast
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Ridge.line (s : Size a c) (u : Ridge a c h P) : Band.pairs P (2*a+k a c) (3*a-5) := by
  have := s.width;have := s.offset;have := u.even
  intro z l r d
  by_cases f : z<2*a+k a c+h
  · exact iff_of_true (u.init _ l f) (u.init _ (by omega) (by omega))
  exact u.pairs z (by omega) r (by omega)

theorem Ridge.ends (s : Size a c) (u : Ridge a c h P) :
    (P (3*a-5) ↔ P (3*a-4)) ∧ ¬P (3*a-3) ∨
    (P (3*a-5) ↔ P (3*a-3)) ∧ ¬P (3*a-4) := by
  have := s.width;have := s.offset;have := u.hi;have ke : k a c=a+1-c := rfl
  by_cases d : h=c-4
  · exact .inl ⟨iff_of_true (u.init _ (by omega) (by omega))
      (u.init _ (by omega) (by omega)),u.endpt d⟩
  exact u.after (by omega)

theorem Ridge.guard (s : Size a c) (u : Ridge a c h P) :
    P (2*a+k a c+1) → P (3*a-4) → P (3*a-5) := by
  intro _ p;rcases u.ends s with ⟨w,_⟩|⟨_,d⟩
  · exact w.mpr p
  exact False.elim (d p)

theorem Ridge.parity (s : Size a c) (u : Ridge a c h P) :
    pop P (2*a+k a c) (3*a-2)%2=0 := by
  have := s.width;have := s.offset;have := s.odd;have := s.even;have ke : k a c=a+1-c := rfl
  have := (u.line s).even (by omega)
  rw [Gap.add _ (j:=3*a-5) (by omega) (by omega)]
  have b : pop P (3*a-5) (3*a-2)%2=0 := by
    by_cases g : P (3*a-5)
    · rcases u.ends s with ⟨w,d⟩|⟨w,d⟩
      · have n : pop P (3*a-5) (3*a-2)+1=3*a-2-(3*a-5) := by
          apply cutCount (x:=3*a-3) (by omega) (by omega)
          intro z l r;by_cases e : z=3*a-3
          · subst z;exact iff_of_false d (by omega)
          rcases show z=3*a-5 ∨ z=3*a-4 by omega with rfl|rfl
          · exact iff_of_true g (by omega)
          exact iff_of_true (w.mp g) (by omega)
        omega
      have n : pop P (3*a-5) (3*a-2)+1=3*a-2-(3*a-5) := by
        apply cutCount (x:=3*a-4) (by omega) (by omega)
        intro z l r;by_cases e : z=3*a-4
        · subst z;exact iff_of_false d (by omega)
        rcases show z=3*a-5 ∨ z=3*a-3 by omega with rfl|rfl
        · exact iff_of_true g (by omega)
        exact iff_of_true (w.mp g) (by omega)
      omega
    rw [pop0 (by
      intro z l r p;rcases show z=3*a-5 ∨ z=3*a-4 ∨ z=3*a-3 by omega with rfl|rfl|rfl
      · exact g p
      · rcases u.ends s with ⟨w,_⟩|⟨_,d⟩
        · exact g (w.mpr p)
        exact d p
      rcases u.ends s with ⟨_,d⟩|⟨w,_⟩
      · exact d p
      exact g (w.mpr p))]
  omega

#print axioms Ridge.parity
end
end NearPass.Index
