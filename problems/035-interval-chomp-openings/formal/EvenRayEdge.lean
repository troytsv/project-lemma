import EvenRayTriple
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

open Blocks

theorem lastTwin (s : Size a c r m) (k : t+1=r) :
    Twin a c (seg (2*a+t)) (a+r-1) (2*a) := by
  have := s.am; have := s.m3; have := s.mc; have := s.rm
  refine ⟨by unfold seg; omega,by unfold seg; omega,by unfold D; omega,by unfold D; omega,?_⟩
  have e : duo a c (seg (2*a+t)) (a+r-1) (2*a)=E a r := by
    funext z; apply propext; unfold duo cut seg E D; omega
  rw [e]; exact exceptional s

theorem triple (s : Size a c r m) (k : t<r) :
    goodAt a c off (seg (2*a+t)) x ↔ late a r m t x := by
  have := s.am; have := s.m3; have := s.rm; have := s.ev
  by_cases h : x<a
  · exact lateLow s h
  by_cases b : t+1<r
  · exact lateShort s b
  have p := lastTwin s (by omega : t+1=r)
  refine iff_of_false ?_ (by unfold late Check; omega)
  intro w
  by_cases v : x<2*a
  · have e := (rows a t).limb s (by omega) v w
    subst x; exact p.left.block w
  by_cases z : x=2*a
  · subst x; exact p.right.block w
  have u : x<2*a+t := w.1
  by_cases z' : x+1<2*a+t
  · have g : Seed a r (seg (2*a+t)) := by intro y _ _ _ _; unfold seg; omega
    rw [show x=2*a+(x-2*a) by omega] at w
    exact (g.high s (by omega) (by omega)).block w
  have eq : cut a c (seg (2*a+t)) x=seg (2*a+(r-2)) := by
    funext j; apply propext; unfold cut D seg; omega
  have q := w.2
  rw [eq] at q
  exact (recursion.mp q).2 ⟨2*a,(lateShort s (by omega : r-2+1<r)).mpr
    (.inr ⟨rfl,by omega,by omega⟩)⟩

theorem tripleWin (s : Size a c r m) (k : t<r) :
    ¬Loss a c off (seg (2*a+t)) := by
  have := s.am; have := s.m3; have := s.rm; have := s.ev
  intro w
  by_cases g : r-m<t ∧ t%2=0
  · exact (recursion.mp w).2 ⟨2*a,(triple s k).mpr (.inr ⟨rfl,g⟩)⟩
  exact (recursion.mp w).2 ⟨r,(triple s k).mpr (.inl ⟨⟨by omega,by omega,by omega⟩,by omega⟩)⟩
#print axioms triple
#print axioms tripleWin

end
end Layers.Ray
