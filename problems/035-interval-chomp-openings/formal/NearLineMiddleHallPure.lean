import NearLineMiddleHallTests
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


theorem dispose (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (v : ∀ z, P z → z<2*a) (u : AFree a c P)
    (n : above a P%2=1) :
    ∃ y, a≤y ∧ P y ∧ AFree a c (cut a c P y) := by
  have := s.width; have := s.offset
  by_cases e : U a P (c-2)%2=0
  · have w : pop P (a+(c-2)) (2*a)%2=1 := by
      unfold above at n; unfold U at e
      rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega)] at n; omega
    obtain ⟨y,j,r,p,mn⟩ := popMin (show pop P (a+(c-2)) (2*a) ≠ 0 by omega)
    have l : a≤y := by omega
    have q : U a (cut a c P y) (c-2)=U a P (c-2) := cPop (by omega) (by omega)
    refine ⟨y,l,p,classify s ll hl (f.keep l) ?_ ?_⟩
    · intro x t h
      rcases h.2.2 with ⟨_,b,i,g,odd⟩|⟨h',_⟩
      · have m : MinB a P b := ⟨g.1.1,fun z d k => g.2 z d (survives k (by omega) (by omega))⟩
        obtain ⟨z,zl,zr,zp⟩ := firstOutside s ll f v u m (by omega) odd w
        have ge : y≤z := Nat.le_of_not_lt (fun d => mn z zl d zp)
        exact transport s ll f v u h t (by omega) (by omega)
      have := v _ h'.1; omega
    intro _ _ g; have := g.shortOdd; omega
  obtain ⟨y,j,r,p,mx⟩ := maxPoint (show pop P a (a+(c-2)) ≠ 0 by unfold U at e; omega)
  have q : U a (cut a c P y) (c-2)+1=U a P (c-2) := dPop (by omega) j r p
  refine ⟨y,j,p,classify s ll hl (f.keep j) ?_ ?_⟩
  · intro x t h
    by_cases l : a+x≤y
    · exact transport s ll f v u h t l (by unfold k; omega)
    have d : U a (cut a c P y) (c-2)=U a (cut a c P y) x := by
      unfold U
      rw [Gap.add _ (j:=a+x) (by omega) (by omega),
        pop0 (l:=a+x) (fun z k m g => mx z (by omega) m g.1),Nat.add_zero]
    have := h.1; omega
  intro _ _ g; have := g.shortOdd; omega

theorem pure (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (v : ∀ z, P z → z<2*a) :
    Loss a c off P ↔ above a P%2=0 ∧ AFree a c P := by
  induction h : above a P using Nat.strongRecOn generalizing P with
  | ind i ih =>
    have child (x : Nat) (l : a≤x) (p : P x) :
        Loss a c off (cut a c P x) ↔ above a (cut a c P x)%2=0 ∧ AFree a c (cut a c P x) := by
      have d : above a (cut a c P x)+1=above a P := dPop (by omega) l (v _ p) p
      exact ih _ (by omega) (f.keep l) (fun z q => v z q.1) rfl
    constructor
    · intro r
      have no := (recursion.mp r).2
      have u : AFree a c P := fun x _ w => no ⟨x,w⟩
      refine ⟨?_,u⟩
      by_cases g : i%2=0
      · exact g
      obtain ⟨x,l,p,k⟩ := dispose s ll hl f v u (by omega)
      have d : above a (cut a c P x)+1=above a P := dPop (by omega) l (v _ p) p
      exact False.elim (no ⟨x,p,(child x l p).mpr ⟨by omega,k⟩⟩)
    rintro ⟨g,u⟩
    apply recursion.mpr
    refine ⟨fun m => m,?_⟩
    rintro ⟨x,p,r⟩
    by_cases l : x<a
    · exact u x l ⟨p,r⟩
    have d : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) (v _ p) p
    have := ((child x (by omega) p).mp r).1; omega

#print axioms pure

end
end NearPass.Hall
