import NearLineMiddleSwitchQDomino
import NearLineMiddlePassCanSpec
import NearLineMiddleProtectedHingeSingle
import NearLineMiddlePassCoreShift
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch


theorem Crest.one (s : Size a c) (f : Crest a c t P) : Quiet a c P (2*a+1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply Index.third s (thirdLaw s) f.toFrame f.fullB (f.before s (by omega) (by omega))
    (f.before s (by omega) (by omega)) (h:=2*a+(a-4)) (by omega) (by omega) _ f.zero
  intro z j h
  by_cases v : z<3*a-3
  · exact f.fullC _ (by omega) v
  apply iff_of_true _ (by omega)
  rcases (show z=3*a-3 ∨ z=3*a-2 ∨ z=3*a-1 by omega) with rfl|rfl|rfl
  · exact f.zed
  · exact f.pen
  exact f.last

theorem Crest.lowC (s : Size a c) (can : CanLaw a c) (f : Crest a c t P)
    (v : x<c-2) : Quiet a c P (2*a+x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  by_cases b : x%2=0 ∨ P (3*a+(x-1))
  · exact f.shallow s v b
  have o : x%2=1 := by
    have m : x%2≠0:= fun m=>b (.inl m)
    omega
  have d : ¬P (3*a+(x-1)) := fun p=>b (.inr p)
  have e : x≤t := by
    apply Classical.byContradiction;intro g
    exact d (f.suffix _ (by omega) (by omega))
  have u : x≤c-7 := by
    apply Classical.byContradiction;intro g
    rw [show x=t by omega] at d
    exact d (f.hold (by omega)).2
  by_cases j : x=1
  · subst x;exact f.one s
  by_cases n : pop P (3*a) (3*a+x)=0
  · apply can f.toCore f.roof f.noTip f.last (iff_of_true f.zed f.pen) (by omega) o u d
    intro z l v _
    exact iff_of_false (popVoid n (by omega) (by omega)) (popVoid n (by omega) (by omega))
  obtain ⟨z,g,h,p,last⟩ := Gap.popmax n
  obtain ⟨i,rfl⟩:= Nat.exists_eq_add_of_le g
  have nz : i≠0:=fun eq=>f.zero (by simpa [eq] using p)
  have w : i≠x-1 :=fun eq=>d (eq ▸ p)
  have even : i%2=0 := by
    apply Classical.byContradiction;intro neg
    exact last _ (by omega) (by omega) ((f.start _ (by omega) (by omega) (by omega)).mp p)
  have shape := f.toCore.shift s (h:=x) (by omega) (by omega) even v o p last
  apply refute (y:=a+(c-1+i))
  exact ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),
    Hinge.singleLaw s (lowLaw s) (Table.highRule s) shape.1 shape.2⟩

#print axioms Crest.lowC
end
end NearPass.Index
