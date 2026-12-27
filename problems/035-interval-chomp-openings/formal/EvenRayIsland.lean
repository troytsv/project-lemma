import EvenRayHigh
import EvenRayStack
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

/- Losing after one of the high pairs on the exceptional board. C can
   be any even subset of the short indicated interval. -/
structure Island (a r m i : Nat) (P : Board) : Prop where
  lo : r<i
  hi : i<a
  odd : i%2=1
  base : ∀ z, z<a → (P z ↔ z≠i)
  top : ∀ z, z<a → (T a P z ↔ z<i ∧ z≠r-1)
  bound : ∀ z, P z → 2*a≤z → 2*a+i-m≤z ∧ z+2<2*a+r
  even : pop P (2*a) (2*a+a)%2=0

def trim (a : Nat) (P : Board) : Board := fun z => P z ∧ z<2*a

theorem Island.bare (g : Island a r m i P) (s : Size a c r m) :
    Loss a c off (trim a P) := by
  have := s.am; have := s.rm; have := s.m3; have := g.hi
  refine filled s g.lo g.hi g.odd (j:=r-1) (by omega) (by omega) (fun _ h => h.2) ?_ ?_
  · intro z h; exact (and_iff_left (by omega : z<2*a)).trans (g.base z h)
  intro z h; exact (and_iff_left (by omega : a+z<2*a)).trans (g.top z h)

theorem Island.clear (g : Island a r m i P) (s : Size a c r m) (u : x≤i-m ∨ a≤x ∧ x≤a+1) :
    ¬goodAt a c off P x := by
  have := s.am; have := s.mc; have := s.m3; have := s.rm; have := g.lo; have := g.hi
  have e : cut a c (trim a P) x=cut a c P x := by
    funext z; apply propext
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨v,d⟩ => ⟨⟨v,by
      by_cases k : z<2*a
      · exact k
      have := g.bound _ v (by omega); unfold D at d; omega⟩,d⟩⟩
  rintro ⟨p,w⟩
  exact (recursion.mp (g.bare s)).2 ⟨x,⟨p,by omega⟩,e.symm ▸ w⟩

theorem Island.above (g : Island a r m i P) (s : Size a c r m)
    (l : a+1<x) (u : x<2*a) (p : P x) : ¬goodAt a c off P x := by
  have := s.am; have := s.mc; have := s.m3; have := s.rm; have := g.lo; have := g.hi
  have := s.ev; have := s.od; have := g.odd
  have b0 : P a := (g.top 0 (by omega)).mpr (by omega)
  let W := duo a c P x a
  have bnd (z) (t : W z) : z<2*a := by
    by_cases e : z<2*a
    · exact e
    have := g.bound z t.1.1 (by omega); have := t.2; unfold D at this; omega
  have top' (z) (t : z<a) : T a W z ↔ T a P z ∧ z≠0 ∧ z≠x-a := by
    change (P (a+z) ∧ ¬D a c x (a+z)) ∧ ¬D a c a (a+z) ↔ _
    unfold T D
    exact ⟨fun ⟨⟨v,_⟩,_⟩ => ⟨v,by omega⟩,fun ⟨v,_⟩ => ⟨⟨v,by omega⟩,by omega⟩⟩
  have bs : pop (T a P) 0 a+1=i-0 := notch (Nat.le_refl 0) (by omega)
    (Nat.zero_le (r-1)) (by omega) (by intro z _ t; rw [g.top z t]; omega)
  have B : pop (T a W) 0 a+2=pop (T a P) 0 a := by
    have px : T a P (x-a) := by unfold T; rwa [show a+(x-a)=x by omega]
    have h := popDrop (P:=T a P) (Q:=fun z => T a P z ∧ z≠0) (Nat.zero_le 0)
      (by omega : 0<a) (show T a P 0 from b0) (by intros; rfl)
    have h' := popDrop (P:=fun z => T a P z ∧ z≠0) (Q:=T a W) (Nat.zero_le (x-a))
      (by omega : x-a<a) ⟨px,by omega⟩ (by intro z _ t; rw [top' z t]; exact and_assoc.symm)
    omega
  apply covered.block
  refine ⟨a,p,b0,by unfold D; omega,by unfold D; omega,
    oddFirst (P:=W) s g.lo g.hi bnd ?_ ?_ (by omega) ?_ ?_⟩
  · intro z t; unfold W duo cut D; rw [g.base z t]; omega
  · intro z t h; exact ((g.top z t).mp ((top' z t).mp h).1).1
  · rw [top' _ (by omega),g.top _ (by omega)]; omega
  · rw [top' _ (by omega)]; omega

end
end Layers.Ray
