import NearLineMiddleRidgeTwoC
namespace NearPass.Index
open Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000



theorem Ridge2.win (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (gl : Anchor.Gap.CenterLaw a c) (gh : Handles a c)
    (front : Anchor.Gap.FrontLaw a c) (f : Ridge2 a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,d⟩
  by_cases j : x<a
  · exact f.toCover.free s x j ⟨p,d⟩
  by_cases v : x<a+(c-2)
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_lt j)
    by_cases t : 3≤i ∧ i%2=1
    · exact f.lowOdd s sw t.1 (by omega) t.2 ⟨p,d⟩
    exact f.toCover.small s (by omega) (by omega) ⟨p,d⟩
  by_cases h : x<2*a-2
  · exact f.toCover.highB s (by omega) h ⟨p,d⟩
  by_cases t : x=2*a-2
  · subst x;exact (recursion.mp d).2 ⟨_,(f.penultimate s).1⟩
  by_cases b : x=2*a-1
  · subst x;exact f.toCover.last s ⟨p,d⟩
  by_cases e : x<2*a+(c-3)
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤x by omega)
    exact f.toCover.short s gl gh (by omega) p ⟨p,d⟩
  by_cases w : x=2*a+(c-3)
  · subst x;exact f.four s ⟨p,d⟩
  by_cases r : x≤2*a+k a c+1
  · exact (recursion.mp d).2 ⟨_,(f.lastPair s sw front (by omega) r p).1⟩
  rcases f.cap s x p with u|eq
  · by_cases m : x=3*a-1
    · subst x
      have y :=(f.left (2*a+(c-2)) (by omega) (by omega)).mpr (by omega)
      exact (recursion.mp d).2 ⟨_,(f.lastPair s sw front (by omega) (by omega) y).2⟩
    exact f.late s (by omega) (by omega) p ⟨p,d⟩
  subst x
  exact (recursion.mp d).2 ⟨_,(f.penultimate s).2⟩

#print axioms Ridge2.win
end
end NearPass.Index
