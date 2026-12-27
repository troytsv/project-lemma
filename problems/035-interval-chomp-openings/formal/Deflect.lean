import ClearBand
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

theorem Span.untouched (s : Span a c r m P) (d : edge r m≤x+1) (u : x<a) :
    low a r (cut a c P x)=low a r P := by
  have := s.away; have := s.size; have := s.rd
  apply popEq; intro j _ h
  rw [hitLow s.toRange u h]
  refine ⟨fun t => t.1,fun t => ⟨t,?_⟩⟩
  have := s.absent j (by omega) t; omega

theorem Span.ridge (s : Span a c r m P) (q : endRow a P)
    (d : m≤x) (u : x≤r) : LowBoard a c r (cut a c P x) := by
  have f := (s.field q).stay x
  have := s.rd; have := s.length
  refine ⟨f,?_⟩
  intro z p
  have := f.bound _ p
  have := p.2; have := s.eq; unfold D at *; omega

theorem Span.high0 (s : Span a c r m P)
    (n : ∀ j, r<j → j<a → ¬T a P j)
    (d : r≤x) (k : x<r+4) : LowBoard a c r (cut a c P x) := by
  have := s.away; have := s.size; have := s.length; have := s.eq
  have e : endRow a (cut a c P x) := by
    intro j p; have := s.limit j p.1
    have := p.2; unfold D at *; omega
  have f := (s.stay x).field e
  refine ⟨f,?_⟩
  intro z p
  have := f.bound _ p
  apply Nat.lt_of_not_ge; intro l
  obtain ⟨j,rfl⟩ : ∃ j,z=a+j := ⟨z-a,by omega⟩
  have := s.absent j (by omega) p.1
  unfold edge at *
  exact n j (by omega) (by omega) p.1

/-- An ordinary move which accidentally enables an early attack can be replaced
    by one reaching the same two population counts without enabling the attack. -/
theorem Veil.redirect (s : Veil a c r m J) (h : Span a c r m P)
    (n : ¬ LowBoard a c r P) (e : J (cut a c P x)) :
    edge r m≤x+1 ∧ x<a ∧ ∃ y, P y ∧ edge r m≤y+1 ∧ y<a ∧
      LowBoard a c r (cut a c P y) ∧ ¬J (cut a c P y) := by
  have := s.coord
  rcases h.clear n with ⟨j,t⟩|⟨q,j,l,u,p⟩
  · have f := h.names t
    have := s.nameAfter f e
    obtain ⟨y,d,k,v,z⟩ := s.useName f
    have r0 : ∀ j, r<j → j<a → ¬T a P j :=
      fun j g u p => s.single (h.rail g u p).2 f x e
    exact ⟨by omega,by omega,y,v,by omega,by omega,h.high0 r0 d k,z⟩
  obtain ⟨y,t⟩ := h.rail l u p
  have := s.railAfter t e
  refine ⟨by omega,by omega,_,y,by omega,by omega,h.ridge q (by omega) (by omega),?_⟩
  exact fun z => s.complete t ((s.fixed (.inl (by omega))).mp z)

theorem Veil.replace (s : Veil a c r m J) (h : Span a c r m P)
    (n : ¬ LowBoard a c r P) (e : J (cut a c P x)) (p : P x)
    (w : Loss a c off (cut a c P x)) : ∃ y, goodAt a c J P y := by
  obtain ⟨d,u,y,q,k,v,t,g⟩ := s.redirect h n e
  obtain ⟨e1,e2⟩ := (s.forced (h.stable x) e).ordinary.mp w
  have := bd u p c; have := bd v q c
  refine ⟨_,q,(s.lowTest t).mpr ⟨by omega,?_,g⟩⟩
  rw [h.untouched d u] at e2
  rw [h.untouched k v,e2]

end
end Layers
