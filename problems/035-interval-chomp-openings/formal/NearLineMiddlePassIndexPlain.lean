import NearLineMiddlePassIndexMove
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

theorem plain (s : Size a c) (pr : Pen.Law a c) (g : i≤a-6) : Law a c i 0 := by
  have := s.width;have := s.offset;have := s.even
  intro P f
  have d := f.stamp.not .p rfl
  refine spine (i:=i) s pr ⟨f.toCore,g,⟨?_,f.lowD _ (by omega) (by omega),d⟩,f.noE s d,?_⟩
  · exact ⟨3*a,by omega,by omega,rfl,by intro z l h;omega,f.stamp.not .o rfl,
      fun _ j k h=>iff_of_true (f.lowD _ (by omega) (by omega)) (f.lowD _ (by omega) (by omega))⟩
  intro z l h
  rcases (show z=3*a-3 ∨ z=3*a-2 ∨ z=3*a-1 by omega) with rfl|rfl|rfl
  · exact f.stamp.not .z rfl
  · exact f.stamp.not .y rfl
  exact f.stamp.not .x rfl

theorem Face.c1 (s : Size a c) (pr : Pen.Law a c) (f : Face a c i n P) (u : on n .z=false) :
    Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset
  apply refute (f.pen s pr (by omega : 1<c-3) rfl (f.stamp.not .z u) _)
  intro _ e
  rw [show 3*a+i-1=4*a-5 by omega];exact f.tip e

theorem absent (f : Face a c i n P) (b : Flag) (u : on n b=false) :
    Quiet a c P (atPoint a c b) := fun p=>f.stamp.not b u p.1

theorem Face.rejectX (s : Size a c) (f : Face a c i n P) (d : on n .o) (h : on n .x) :
    Quiet a c P (3*a-1) := refute (f.xPair s (f.stamp.has .o d) (f.stamp.has .x h)).2

theorem viaY (s : Size a c) (pr : Pen.Law a c) (g : i≤a-6) : Law a c i 18 := by
  have := s.width;have := s.offset
  apply solve s rfl (by intro h;contradiction) (by decide) (fun h _=>h.c1 s pr rfl) (by intro P f t;omega)
  intro P f
  have b := f.dropP (m:=16) s .y rfl rfl rfl rfl (by decide) (plain s pr g)
  exact ⟨absent f .z rfl,refute b.1,absent f .x rfl,absent f .o rfl,refute b.2⟩

theorem viaX (s : Size a c) (pr : Pen.Law a c) (g : i≤a-6) : Law a c i 20 := by
  have := s.width;have := s.offset
  apply solve s rfl (by intro h;contradiction) (by decide) (fun h _=>h.c1 s pr rfl) (by intro P f t;omega)
  intro P f
  have b := f.dropP (m:=16) s .x rfl rfl rfl rfl (by decide) (plain s pr g)
  exact ⟨absent f .z rfl,absent f .y rfl,refute b.1,absent f .o rfl,refute b.2⟩

#print axioms viaY
#print axioms viaX

end
end NearPass.Index
