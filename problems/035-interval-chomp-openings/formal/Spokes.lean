import Offset
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Bright.trim (s : Bright a c r m w P) (i) :
    Bright a c r m w (cut a c P (2*a+i)) := by
  have := s.length; have := s.pivot; have := s.away
  have e := (keepAB a c i P).2
  refine ⟨s.toDeck.top _,s.pivot,s.parity,fun z d => (e _ (by omega)).mpr (s.leftB z d),
    s.strike.onTop (by omega) _ _,s.back.keep s.toParams i,?_⟩
  rw [fee,centers,popEq (Q:=T a P) (l:=w) (r:=m) (fun j _ h => e j (by omega)),
    popEq (Q:=T a P) (l:=m) (r:=r) (fun j _ h => e j (by omega))]
  exact s.price

theorem Bright.turn (σ : Pass a c) (s : Bright a c r m w P)
    (d : (top a P 0 ∧ T a P 2) ∨ (¬top a P 0 ∧ right a r P 2%2=1))
    (p : T a P 1)
    (al : ∀ i, i≤r → pair a r P i → failed a c σ.J P i)
    (h : ∀ i, top a P i → failed a c σ.J P (2*a+i)) :
    Loss a c σ.J P := by
  apply recursion.mpr
  refine ⟨σ.fresh s.toBase,?_⟩
  rintro ⟨x,e,g⟩
  by_cases u : x<a
  · by_cases k : x≤r
    · by_cases l : pair a r P x
      · exact al x k l g
      exact σ.early s.toBase k (s.early k l) g
    exact s.farSide σ (by omega) u s.back g
  by_cases k : x<2*a
  · obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    exact s.middle σ p d (i:=i) (by omega) e g
  obtain ⟨i,rfl⟩ : ∃ i, x=2*a+i := ⟨x-2*a,by omega⟩
  exact h i e g

theorem Bright.allLow (σ : Pass a c) (s : Bright a c r m w P) (p : T a P 1)
    (d : (top a P 0 ∧ T a P 2) ∨ (¬top a P 0 ∧ right a r P 2%2=1))
    (al : ∀ i, i≤r → pair a r P i → pop (top a P) 0 i%2=1)
    (low : ∀ i, top a P i → i<w) (e : ¬T a P (a-1) ∨ ¬top a P 0) :
    Loss a c σ.J P := by
  have := s.pivot; have := s.away
  apply s.turn σ d p
  · intro i u g
    exact s.opposition σ u s.z (fun v => by rw [s.prefixC (pair.ext s.toParams u g).2,al i u v])
  intro i v
  have q := (s.cutTop s.pivot i).mpr ⟨v,low i v⟩
  apply reply (y:=w)
  · have := s.length; exact ⟨s.floor w (by omega),by unfold D; omega⟩
  rw [swap]
  exact s.cPair σ s.pivot s.strike s.z (by rw [s.prefixC s.pivot,al w (by omega) s.strike]) q (.inr e)

theorem Bright.openEnd (σ : Pass a c) (s : Bright a c r m w P) (t : top a P 0)
    (al : ∀ i, i≤r → pair a r P i → pop (top a P) 0 i%2=1)
    (low : ∀ i, top a P i → i<w) (e : ¬T a P (a-1)) :
    Loss a c σ.J P := by
  by_cases l : w=1
  · exact s.small σ t low l
  have := s.parity
  exact s.allLow σ (s.leftB 1 (by omega)) (.inl ⟨t,s.leftB 2 (by omega)⟩) al low (.inl e)
#print axioms Bright.openEnd
end
end Layers
