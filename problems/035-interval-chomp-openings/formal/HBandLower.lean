import HBandReturn
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem shieldFar (g : Frame a c r d) (wide : 4*c≤a+4) (s : Band a c r d i P)
    (p : P x) (u : x<a) (h : x=0 ∨ i<x) (e : left a P i%2=0) :
    ¬Loss a c (triple a) (cut a c P x) := by
  have := s.two; have := s.early
  have z : bs a P 0 0%2=0 := rfl
  intro w; apply (recursion.mp w).2
  by_cases l : x=2*c-3
  · exact ⟨0,shield g wide s p u (by omega) (j:=1)
      (.inr (.inr ⟨.inl ⟨l,rfl⟩,rfl,rfl,rfl⟩)) z⟩
  rcases h with hx|hx
  · exact ⟨2*c-3,shield g wide s p u (by omega) (j:=1)
      (.inr (.inr ⟨.inr ⟨hx,rfl⟩,rfl,rfl,rfl⟩)) z⟩
  exact ⟨2*c-3,shield g wide s p u (by omega) (j:=0) (b:=0) (t:=i)
    (.inr (.inl ⟨hx,l,rfl,rfl,rfl,rfl⟩)) e⟩

theorem shieldAll (g : Frame a c r d) (wide : 4*c≤a+4) (s : Band a c r d i P)
    (p : P x) (u : x<a) (e : fullBand a r i P) :
    ¬Loss a c (triple a) (cut a c P x) := by
  have hx : x≠i := fun t=>s.gap (t ▸ p)
  by_cases l : x=0 ∨ i<x
  · exact shieldFar g wide s p u l e.1
  intro w
  exact (recursion.mp w).2 ⟨0,shield g wide s p u (by omega) (j:=c-1) (b:=r+i) (t:=a)
    (.inl ⟨by omega,by omega,.inr rfl,rfl,rfl,rfl⟩) e.2.1⟩

end
end EvenH
