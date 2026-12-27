import NearLineMiddlePassIndex
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def OptionalAt (a c x : Nat) := (3*a-3≤x ∧ x≤3*a) ∨ x=3*a+(c-2) ∨ 4*a≤x

theorem Scar.play (s : Size a c) (f : Scar a c i P) (h : OptionalAt a c x) :
    Scar a c i (cut a c P x) := by
  have := s.width; have := s.offset; have := f.hi
  unfold OptionalAt at h
  refine ⟨⟨f.toFrame.keep (by omega),f.lo,f.hi,f.odd,
    fun _ l u=>survives (f.fullB _ l u) (by omega) (by omega),
    fun _ l u=>⟨fun p=>(f.fullC _ l u).mp p.1,
      fun g=>survives ((f.fullC _ l u).mpr g) (by omega) (by omega)⟩,
    fun _ l u w=>survives (f.fullD _ l u w) (by omega) (by omega)⟩,
    fun _ l u=>survives (f.lowD _ l u) (by omega) (by omega),
    fun _ p=>f.roof _ p.1,fun _ p=>f.start _ p.1⟩

theorem Live.play (s : Size a c) (f : Live a c i P) (h : OptionalAt a c x) :
    Live a c i (cut a c P x) := by
  have := s.width;have := s.offset
  exact ⟨f.1.play s h, fun e=>survives (f.2 e) (by unfold OptionalAt at h;omega)
    (by unfold OptionalAt at h;omega)⟩

theorem Scar.noE (s : Size a c) (f : Scar a c i P) (h : ¬P (3*a+(c-2))) :
    ∀ z, P z → z<4*a := by
  have := s.width;have := s.offset;have := f.lo;have := f.hi
  unfold k at *
  intro z p;by_cases j : z<4*a
  · exact j
  have := f.start _ p (by omega);have := f.roof _ p
  exact False.elim (h (f.field.2.2 _ p _ (.inr (by omega)) (by unfold D;omega)))

theorem Scar.limit (s : Size a c) (f : Scar a c i P) (h : ¬P x)
    (_l : 3*a-3≤x) (r : x≤3*a) :
    ∀ z, P z → 4*a≤z → x+2*a+1-c≤z := by
  have := s.width;have := s.offset
  intro z p j;by_cases k : x+2*a+1-c≤z
  · exact k
  exact False.elim (h (f.field.2.2 _ p _ (.inr (by omega)) (by unfold D;omega)))

theorem Scar.count (s : Size a c) (f : Scar a c i P) (l : 3*a-3≤x) (r : x≤3*a) :
    E a (cut a c P x)=pop P (x+2*a+1-c) (4*a+i) := by
  have := s.width;have := s.offset;have := f.hi
  by_cases g : 4*a+i≤x+2*a+1-c
  · unfold E
    rw [pop0 (l:=4*a) (by intro z j t p;have := f.roof _ p.1;have := p.2;unfold D at this;omega),
      pop0 (by intro z j t p;omega)]
  unfold E
  rw [Gap.add _ (j:=4*a+i) (by omega) (by omega),
    Gap.add _ (j:=x+2*a+1-c) (by omega) (by omega),
    pop0 (l:=4*a) (by intro z j t p;have := p.2;unfold D at this;omega),
    pop0 (l:=4*a+i) (by intro z l t p;have := f.roof _ p.1;omega),
    Nat.zero_add,Nat.add_zero]
  exact popEq (fun _ _ _=>⟨And.left,fun h=>⟨h,by unfold D;omega⟩⟩)

theorem Scar.flat (s : Size a c) (f : Scar a c i P) (h : ¬P (3*a+(c-2))) :
    E a P=0 := pop0 (by intro z j t p;have := f.noE s h z p;omega)

theorem Scar.same (s : Size a c) (f : Scar a c i P) (h : ¬P y)
    (l : 3*a-3≤x) (r : x≤y) (w : y≤3*a) :
    E a (cut a c P x)=E a P := by
  have := s.width;have := s.offset
  exact popEq (fun _ j _=>⟨And.left,fun p=>⟨p,by
    have := f.limit s h (by omega) w _ p j;have := f.roof _ p;have := f.hi;unfold D;omega⟩⟩)

theorem Stamp.cutE (s : Size a c) (f : Stamp a c P n) (d : 4*a≤x) :
    Stamp a c (cut a c P x) n := by
  have := s.width;have := s.offset
  exact f.preserves (fun _ _ _ _=>⟨And.left,fun p=>survives p (by omega) (by omega)⟩)

#print axioms Scar.noE

end
end NearPass.Index
