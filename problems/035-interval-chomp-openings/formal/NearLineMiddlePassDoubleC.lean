import NearLineMiddlePassDoubleHinge
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Spur (a c h : Nat) (P : Board) : Prop extends Frame a c P where
  lo : 3≤h
  odd : h%2=1
  hi : h≤c-7
  row : ∀ z, a≤z → z<2*a → P z
  cols : ∀ z, 2*a≤z → z<3*a → (P z ↔ z<3*a-5 ∧ z≠2*a+h)
  strip : ∀ z, 3*a≤z → (P z ↔ 3*a<z ∧ z<3*a+(h-1) ∨ 3*a+k a c+h≤z ∧ z<4*a-5)

def SpurLaw (a c : Nat) := ∀ {P h}, Spur a c h P → Loss a c off P

theorem Double.spur (s : Size a c) (law : SpurLaw a c) (f : Double a c (a-4) l r P)
    (x : ¬P (3*a-1)) (e : l%2=0) (u : l≤c-8) :
    Quiet a c P (2*a+(l+1)) := by
  have := s.width;have := s.offset;have := f.low;have := f.sep;have := f.high
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+(l+1)) (3*a-5)
  apply refute (y:=3*a-5)
  refine ⟨survives ((f.fullC _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),
    law (P:=Q) (h:=l+1) ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,
      fun _ j h=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ j h),?_,?_⟩⟩
  · intro z j h;unfold Q;rw [duoBefore (by omega) (by omega)]
    by_cases y : z<3*a-3
    · rw [f.fullC _ j y];omega
    exact iff_of_false (fun p=>by
      have : z≠3*a-3 := fun t=>f.blank (t ▸ p.1)
      have : z≠3*a-2 := fun t=>f.noneY (t ▸ p.1)
      have : z≠3*a-1 := fun t=>x (t ▸ p.1)
      omega) (by omega)
  intro z j;unfold Q;rw [duoEq];unfold D
  constructor
  · rintro ⟨p,d⟩
    have := f.noD s p j (f.roof _ p)
    have : z≠4*a-5 := fun h=>f.tip rfl (h ▸ p)
    have : z≠3*a+l := fun h=>by have := (f.mask _ (by omega) (by omega)).mp (h ▸ p);omega
    have : z≠3*a := fun h=>f.origin (h ▸ p)
    omega
  rintro (p|p)
  · exact ⟨(f.mask _ j (by omega)).mpr (by omega),by omega⟩
  exact ⟨f.fullD _ (by omega) (by omega) (by omega),by omega⟩

theorem Double.entry (s : Size a c) (f : Double a c i (c-4) r P) :
    Quiet a c P (2*a+(c-3)) := by
  have := s.width;have := s.offset;have := f.sep
  let Q := duo a c P (2*a+(c-3)) (a+(c-1))
  apply refute (y:=a+(c-1))
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),
    brief s (P:=Q) (duoFrame f.toFrame (by omega) (by omega)) ?_ ?_ ?_⟩
  · intro z j h;unfold Q;rw [duoEq,and_iff_right (f.fullB _ j h)];unfold D;omega
  · intro z j h;unfold Q;rw [duoEq];unfold D
    exact ⟨by rintro ⟨_,_⟩;omega,fun p=>⟨f.before s j (by omega),by omega⟩⟩
  intro z j;unfold Q;rw [duoEq];unfold D
  by_cases k : z<3*a+(c-2)
  · rw [f.mask _ j k];omega
  exact iff_of_false (fun p=>by have := p.2;omega) (by omega)

end
end NearPass.Index
