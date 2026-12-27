import EvenRayIsland
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

theorem Island.under (g : Island a r m i P) (s : Size a c r m)
    (l : i-m<x) (u : x<a) (p : P x) : ¬goodAt a c off P x := by
  have := s.am; have := s.mc; have := s.m3; have := s.rm; have := g.lo; have := g.hi
  have := s.ev; have := s.od; have := g.odd
  let y := i-r+1
  have hy : y=i-r+1 := rfl
  have q : P y := (g.base _ (by omega)).mpr (by omega)
  let W := duo a c P x y
  have bnd (z) (t : W z) : z<2*a := by
    by_cases e : z<2*a
    · exact e
    have := g.bound z t.1.1 (by omega); have := t.2; unfold D at this; omega
  have top' (z) (t : z<a) : T a W z ↔ z<y := by
    change (T a P z ∧ ¬D a c x (a+z)) ∧ ¬D a c y (a+z) ↔ _
    rw [g.top z t]; unfold D; omega
  have bots := botOne g.hi g.base
  have dx := Layers.bd u p c
  have dy := Layers.bd (by omega : y<a) (show cut a c P x y from ⟨q,by unfold D; omega⟩) c
  have bs : pop (T a W) 0 a=y-0 := band (Nat.le_refl 0) (by omega)
    (by intro z _ t; rw [top' z t]; omega)
  apply covered.block
  refine ⟨y,p,q,by unfold D; omega,by unfold D; omega,?_⟩
  refine evenRows (P:=W) s bnd (by unfold W duo; omega) (by omega) ?_ ?_
  · intro z t b; rw [top' z t] at b; omega
  intro z t b v h _
  rw [top' z t] at b
  exact ⟨⟨(g.base _ (by omega)).mpr (by omega),by unfold D; omega⟩,by unfold D; omega⟩

theorem Island.loss (g : Island a r m i P) (s : Size a c r m) : Loss a c off P := by
  have := s.am; have := s.mc; have := s.m3; have := s.rm
  induction eq : pop P (2*a) (2*a+a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    refine recursion.mpr ⟨fun f => f,?_⟩
    rintro ⟨x,p,w⟩
    by_cases u : x≤i-m ∨ a≤x ∧ x≤a+1
    · exact g.clear s u ⟨p,w⟩
    by_cases v : x<a
    · exact g.under s (by omega) v p ⟨p,w⟩
    by_cases k : x<2*a
    · exact g.above s (by omega) k p ⟨p,w⟩
    have := g.bound _ p (by omega)
    obtain ⟨y,l,b,q,h,_⟩ := rowPair (by omega) (by omega) p g.even
    have e := dropPair (c:=c) (by omega) (by omega) p g.even l b q h
    refine (recursion.mp w).2 ⟨y,⟨q,by unfold D; omega⟩,?_⟩
    refine ih (P:=duo a c P x y) _ (by omega : pop (duo a c P x y) (2*a) (2*a+a)<n)
      ⟨g.lo,g.hi,g.odd,?_,?_,fun _ f => g.bound _ f.1.1,e.1⟩ rfl
    · intro z t; unfold duo cut D; rw [g.base z t]; omega
    intro z t
    change (T a P z ∧ ¬D a c x (a+z)) ∧ ¬D a c y (a+z) ↔ _
    rw [g.top z t]; unfold D; omega

end
end Layers.Ray
