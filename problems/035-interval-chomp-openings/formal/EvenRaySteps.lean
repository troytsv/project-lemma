import EvenRayCommon
import EvenRayStack
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

theorem Seed.stairs (g : Seed a r P) (s : Size a c r m)
    (l : 1≤i) (u : i<r) (h : i≤m ∨ i%2=1) : Twin a c P i a := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.mc; have := s.rm
  refine ⟨g.rowA s (by omega),g.rowB (x:=0) s (by omega) (by omega),by unfold D; omega,by unfold D; omega,?_⟩
  let W := duo a c P i a
  have bot' (z) (t : z<a) : W z ↔ z≠i := g.base s (by omega) (by omega) t
  have top' (z) (t : z<a) : T a W z ↔ (1≤z ∧ z<i) ∨ r+i≤z := by
    unfold T W duo cut D
    constructor
    · rintro ⟨⟨_,_⟩,_⟩; omega
    intro f; exact ⟨⟨g.rowB s t (by omega),by omega⟩,by omega⟩
  have spl : Split a c r W := by
    refine ⟨field s ?_ ?_,?_⟩
    · rintro z ⟨⟨_,d⟩,d'⟩; unfold D at d d'; omega
    · intro z t w x _ _; rw [top' z t] at w; rw [bot' x (by omega)]; omega
    · intro x l' w y _ q b; rw [top' x (by omega)] at w; rw [top' y q] at b; omega
  have bots := botOne (by omega) bot'
  have lo : low a r W=i-1 := band (by omega) (by omega)
    (by intro z _ t; rw [top' z (by omega)]; omega)
  have hi : high a r W=a-(r+i) := band (by omega) (by omega)
    (by intro z v t; rw [top' z t]; omega)
  apply (Layers.loss spl).mpr
  by_cases e : i%2=1
  · exact .inl ⟨by omega,by omega,by omega⟩
  have first' : first a r W 1 := by
    refine ⟨by omega,(top' _ (by omega)).mpr (by omega),?_⟩
    intro z h'; rw [top' z (by omega)]; omega
  exact .inr ⟨by omega,by omega,1,first',by omega⟩

theorem Seed.roof (g : Seed a r P) (s : Size a c r m)
    (l : m<i) (u : i≤r) (e : i%2=0) (w : i=r → P (a+r-1) ∧ P (2*a+r-1))
    (p : i-m≤j) (q : j<i) : Twin a c P i (2*a+j) := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.mc; have := s.rm
  have B (x) (v : x<i) : P (a+x) := by
    by_cases h : x+1=r
    · rw [show a+x=a+r-1 by omega]; exact (w (by omega)).1
    exact g.rowB s (by omega) h
  have C (x) (v : 0<x) (t : x<i) : P (2*a+x) := by
    by_cases h : x+1=r
    · rw [show 2*a+x=2*a+r-1 by omega]; exact (w (by omega)).2
    exact g _ (by omega) (by omega) (by omega) (by omega)
  refine ⟨g.rowA s (by omega),C _ (by omega) q,by unfold D; omega,by unfold D; omega,?_⟩
  let W := duo a c P i (2*a+j)
  have bot' (z) (t : z<a) : W z ↔ z≠i := g.base s (by omega) (by omega) t
  have bots := botOne (by omega) bot'
  have bs : pop W a (a+a)=a+i-a := by
    apply band (by omega) (by omega)
    intro z v t; unfold W duo cut D
    constructor
    · rintro ⟨⟨_,_⟩,_⟩; omega
    intro f; refine ⟨⟨?_,by omega⟩,by omega⟩
    rw [show z=a+(z-a) by omega]; exact B _ (by omega)
  have cs : pop W (2*a) (2*a+a)+1=2*a+i-(2*a+i-m) := by
    apply notch (x:=2*a+j) (by omega) (by omega) (by omega) (by omega)
    intro z v t; unfold W duo cut D
    constructor
    · rintro ⟨⟨_,_⟩,_⟩; omega
    intro f; refine ⟨⟨?_,by omega⟩,by omega⟩
    rw [show z=2*a+(z-2*a) by omega]; exact C _ (by omega) (by omega)
  unfold bot at bots
  apply stack (P:=W) s (by rw [Nat.zero_add]; omega) (by omega) (by omega)
  · rintro z ⟨⟨_,d⟩,_⟩; unfold D at d; omega
  · exact (bot' _ (by omega)).mpr (by omega)
  · intro _ _ _; exact ⟨⟨B 0 (by omega),by unfold D; omega⟩,by unfold D; omega⟩

end
end Layers.Ray
