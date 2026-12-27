import NearLineMiddlePassCoreRow
import NearLineMiddleProtectedSpineTail
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Core.shallow (s : Size a c) (f : Core a c i P)
    (u : t<c-2) (g : t%2=0 ∨ P (3*a+(t-1))) :
    ¬goodAt a c off P (2*a+t) := by
  have := s.width;have := s.offset
  let y := a+(c-1)+2*(t/2)
  have z := initialZone (P:=first a c) s ⟨fun _ p=>p,fun _ _ p=>p,fun _ _ _ p _=>p⟩
  have h := (common s).lo z u (.inr (.inr (by omega)))
  have e : duo a c (first a c) (2*a+t) y=duo a c P (2*a+t) y := by
    funext b;apply propext
    rw [duoEq,duoEq]
    refine ⟨fun p=>⟨?_,p.2⟩,fun p=>⟨f.field.1 _ p.1,p.2⟩⟩
    have d:=p.2;unfold D y at d
    by_cases l : b<a
    · exact f.base b l p.1
    by_cases k : b<2*a
    · exact f.fullB _ (by omega) k
    by_cases v : b<3*a
    · exact f.before s (by omega) (by omega)
    exact (show 3*a+(t-1)=b by omega) ▸ g.resolve_left (by omega)
  exact refute (y:=y) ⟨survives (f.fullB _ (by unfold y;omega) (by unfold y;omega))
    (by unfold y;omega) (by unfold y;omega),by change Loss a c off (duo a c P _ _);rw [←e];exact h.2⟩

theorem Core.tail (s : Size a c) (f : Core a c i P)
    (u : r=c-5 ∨ r=c-4) (no : ¬P (3*a-2)) (endpt : P (3*a-3) ↔ r=c-4)
    (q : i=a-4 ↔ r=c-4) :
    goodAt a c off (cut a c P (2*a-1)) (a+(c-5)) := by
  have := s.width;have := s.offset
  have := f.long s;have := f.hi
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a-1) (a+(c-5))
  have w : ∀ z, 2*a≤z → (Q z ↔ z<2*a+(c-5) ∨ z=2*a+k a c+r) := by
    intro z l;unfold Q;rw [duoEq];unfold D
    by_cases m : z<3*a-3
    · rw [f.fullC _ l m];omega
    by_cases h : z=3*a-3
    · subst z;rw [endpt];omega
    have : z=3*a-2 → ¬P z := fun t=>t.symm ▸ no
    exact ⟨fun p=>by have : z≠3*a-2 := fun h => this h p.1;omega,by omega⟩
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),
    SpineBand.tailLaw s (lowLaw s) (Table.highRule s) (r:=r) (h:=c-5) (P:=Q) ?_⟩
  refine ⟨duoFrame f.toFrame (by omega) (by omega),.inl ⟨rfl,by omega⟩,?_,
    (w _ (by omega)).mpr (by omega),(w _ (by omega)).mpr (by omega),?_,
    (w _ (by omega)).mpr (by omega),(w _ (by omega)).mpr (by omega),?_⟩
  · intro t g;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
  · intro t j l h;rw [w _ (by omega),w _ (by omega)];omega
  intro t p;by_cases v : t<2*a
  · omega
  exact (w _ (by omega)).mp p

#print axioms Core.shallow
#print axioms Core.tail

end
end NearPass.Fold
