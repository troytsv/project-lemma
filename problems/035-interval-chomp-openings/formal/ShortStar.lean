import SingleHit
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Base.edge (σ : Pass a c) (s : Base a c r m P) (h : top a P 0)
    (b : T a P (a-1)) : failed a c σ.J P (m-1) := by
  have := s.length; have := s.size; have := s.cm; have := s.away
  apply σ.early s (by omega)
  have := s.down; have := s.a0
  have z := (cDown s.toCeiling h (x:=0) (by omega)).1
  have q : cut a c P (m-1) 1 := ⟨s.floor 1 (by omega),by unfold D; omega⟩
  have := bd (a:=a) (by omega) (s.floor (m-1) (by omega)) c
  have := bd (a:=a) (by omega) q c
  let Q := duo a c P (m-1) 1
  have n : top a Q 0 := ⟨⟨h,by unfold D; omega⟩,by unfold D; omega⟩
  have f : T a Q 0 := ⟨⟨z,by unfold D; omega⟩,by unfold D; omega⟩
  have l : ∀ i, i<r → T a Q i → i=0 := by
    intro i w p; have := (hitLow s.toRange (by omega) w).mp p; omega
  have k : ∀ i, top a Q i → i=0 := by
    intro i p; have := cutFloor (s.stay (m-1)) (by omega) p; omega
  have u : low a r Q=1 := popSingle (by omega) (by omega) f (fun i _ d => l i d)
  have t : num a Q=1 := popSingle (by omega) (by omega) n (fun i _ _ => k i)
  have a1 : bot a Q%2=0 := by unfold Q duo; omega
  have v : Fork a c r m Q := by
    refine ⟨⟨(s.stay _).stay _,fun i p => by rw [k i p]; omega⟩,f,?_,?_,?_⟩
    · intro i d p; rw [l i d p]; omega
    · exact ⟨⟨b,by unfold D; omega⟩,by unfold D; omega⟩
    · intro j u e p
      have := (hitHigh s.toRange (by omega) (by omega) u e).mp p.1
      omega
  exact answer q (star (P:=Q) ⟨v,a1,by omega,n,by omega⟩)

theorem Bright.window (σ : Pass a c) (s : Bright a c r m w P) (o : only a r w P)
    (v : ∀ i, top a P i → i<w) (l : 3≤w) (k : num a P%2=1) (g : right a r P 2%2=1) :
    Loss a c σ.J P := by
  by_cases d : top a P 0
  · exact s.solo σ o v d k
  have := s.pivot; have := s.length
  apply s.allLow σ (s.leftB 1 (by omega)) (.inr ⟨d,g⟩) _ v (.inr d)
  intro i u p
  rw [o i u p,←subTop (by omega) v,k]

theorem cutTopSame (s : Ceiling a c r m P) (_d : i<a) (j : Nat) :
    top a (cut a c P (2*a+j)) i ↔ top a P i ∧ i≠j := by
  exact ⟨fun p => ⟨p.1,fun e => p.2 (.inl (by rw [e]))⟩,
    fun h => touches s j i h.1 (Ne.symm h.2)⟩
end
end Layers
