import HForkY
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem forkLoss (g : Frame a c r d) (hc : 6≤c) (wide : 4*c≤a+4) (s : Fork a c r d P) :
    Loss a c (triple a) P := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine recursion.mpr ⟨s.toBand.shut g,?_⟩
  rintro ⟨x,p,w⟩
  by_cases y : x=1 ∨ x=a
  · exact (recursion.mp w).2 ⟨a-2,forkY g hc s y⟩
  have v := Fork.bands g s
  by_cases h : x<a
  · have t : x≠2 := fun z => s.gap (z ▸ p)
    exact shieldFar g wide s.toBand p h (by omega) (by omega) w
  have l := Nat.le_of_not_gt h
  rcases (s.only g _ l).mp p with t|t|⟨j,k⟩|t
  · exact y (.inr t)
  · subst x; exact (recursion.mp w).2 ⟨_,forkB1 g hc s⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    have := takeRight g (i:=2) (j:=i) (by omega) (by omega) (P:=P) p
    exact oddBand g wide (s.toBand.above l) (.inr ⟨by omega,by omega⟩) w
  subst x
  have := takeC g (i:=2) (by omega) (by omega) s.secondC
  exact oddBand g wide (s.toBand.above l) (.inr ⟨by omega,by omega⟩) w

theorem attackTwo (g : Frame a c r d) (hc : 6≤c) (wide : 4*c≤a+4) (f : Ready a c d P)
    (b : ∀ j, j<2 → T a P j) (t : ∀ j, r+2≤j → j<a → T a P j)
    (p : ¬C a P 0) (q : C a P 1) : goodAt a c (triple a) P 2 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  exact ⟨f.2.1 2 (by omega) (.inl (by omega)),forkLoss g hc wide (forkAt g f b t p q)⟩

#print axioms attackTwo

end
end EvenH
