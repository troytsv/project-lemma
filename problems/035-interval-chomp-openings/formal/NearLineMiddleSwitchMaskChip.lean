import NearLineMiddleSwitchMaskRows
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch

theorem Chip.low (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c) : EarlyLaw a c := by
  intro i n t tip P b f w l v e
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.pos;have :=f.edge
  by_cases z : P (3*a)
  · have q := w z;unfold Inner at q
    have g : ∀ j,3*a≤j → j<3*a+b → j≠3*a+t → P j := by
      intro j a1 a2 ne
      by_cases d : j=3*a
      · exact d.symm ▸ z
      exact (f.gap _ (by omega) (by omega)).mpr ne
    apply f.toCore.tiny s l v e
    by_cases d : b≤t
    · left
      refine ⟨g _ (by omega) (by omega) (by omega),?_⟩
      intro j l v w
      exact iff_of_true (g _ (by omega) (by omega) (by omega)) (g _ (by omega) (by omega) (by omega))
    right
    refine ⟨3*a+t,by omega,by omega,by omega,?_,?_,?_⟩
    · intro j l v w
      exact iff_of_true (g _ (by omega) (by omega) (by omega)) (g _ (by omega) (by omega) (by omega))
    · intro p;exact (f.gap _ (by omega) (by omega)).mp p rfl
    intro j l v w
    exact iff_of_true (g _ (by omega) (by omega) (by omega)) (g _ (by omega) (by omega) (by omega))
  apply actRow s wl ox f.toCore l v e
  apply Switch.mask l e (q:=1) (r:=c-2) (by omega) rfl f.pos f.edge (by omega)
  intro j l r
  by_cases d : j=3*a
  · subst j;exact iff_of_false z (by omega)
  rw [f.gap _ (by omega) (by omega)];omega

#print axioms Chip.low
end
end NearPass.Index
