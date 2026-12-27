import HProngs
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem prongLoss (g : Frame a c r d) (s : Prongs a c d P) :
    Loss a c (triple a) P := by
  induction e : bot a P using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have := g.eq; have := g.len; have := g.width; have := g.four
    have := g.even; have := g.dEven; have := g.par
    refine recursion.mpr ⟨fun h=>h.1 (s.base g (by omega) (by omega) (by omega)),?_⟩
    rintro ⟨x,p,w⟩
    apply (recursion.mp w).2
    by_cases l : x<a
    · by_cases u : 0<x ∧ x<c-1
      · obtain ⟨y,j,h,t,m⟩ := popOther u.1 u.2 p (s.even g)
        have v : cut a c P x y := (hkeep l (by omega)).mpr ⟨t,m⟩
        have a1 := bd l p c
        have a2 := bd (a:=a) (by omega) v c
        have := s.level
        refine ⟨y,v,ih _ (show bot a (cut a c (cut a c P x) y)<k by omega)
          ⟨next (next s.row _) _,⟨⟨s.p,by unfold D; omega⟩,by unfold D; omega⟩,
            ⟨⟨s.q,by unfold D; omega⟩,by unfold D; omega⟩,
            fun z h' f=>s.limit z h' f.1.1,by omega⟩ rfl⟩
      by_cases z : x=0
      · have v := prongClear g s l p (y:=2*a-1) (.inl ⟨z,rfl⟩)
        exact ⟨_,v.1,v.2.2⟩
      have v := prongClear g s l p (y:=a) (.inr ⟨by omega,rfl⟩)
      exact ⟨_,v.1,v.2.2⟩
    have pair (y) (h : y=0 ∧ x=2*a-1 ∨ c-1≤y ∧ x=a) (u : y<d) :
        goodAt a c (triple a) (cut a c P x) y := by
      have v := prongClear g s (x:=y) (by omega)
        (s.base g (by omega) (by omega) (.inl u)) h
      exact ⟨v.2.1,show Loss _ _ _ (duo _ _ P x y) from (swapped a c P y x) ▸ v.2.2⟩
    rcases s.limit _ (by omega) p with t|t
    · exact ⟨c-1,pair _ (.inr ⟨Nat.le_refl _,t⟩) (by omega)⟩
    exact ⟨0,pair _ (.inl ⟨rfl,t⟩) (by omega)⟩

#print axioms prongLoss

end
end EvenH
