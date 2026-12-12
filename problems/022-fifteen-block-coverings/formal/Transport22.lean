import Necessary22

open Finset
namespace Stars15.Grid

/-- The family and zero-extended function from the converse construction,
up to one permutation. The weight identity holds on every subset. -/
theorem transport (s : Family) (w : Edge → ℝ)
    (meet : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (nonneg : ∀ p ∈ s, 0 ≤ w p)
    (cap : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24)
    (mass : (∑ p ∈ s, w p) = 81) :
    ∃ (σ : Equiv.Perm Site) (M : Matrix43),
      (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 9) ∧ (∀ j, ∑ i, M i j = 12) ∧
      s.filter (fun p => 0 < w p) = (support M).image (fun p => p.image σ) ∧
      (∀ p : Edge, (if p.image σ ∈ s then w (p.image σ) else 0) = weight M p) := by
  obtain ⟨σ,M,nn,r,k,mem,f,g,off⟩ := necessity s w meet nonneg cap mass
  have eq : s.filter (fun p => 0 < w p) = (support M).image (fun p => p.image σ) := by
    ext e
    rw [mem,mem_image]
    constructor
    · rintro (⟨u,rfl⟩ | ⟨b,hb,rfl⟩)
      · exact ⟨point u,(mem_support M _).mpr (.inl ⟨u,rfl⟩),rfl⟩
      · exact ⟨cell b,(mem_support M _).mpr (.inr ⟨b,hb,rfl⟩),rfl⟩
    · rintro ⟨p,hp,rfl⟩
      rcases (mem_support M p).mp hp with ⟨u,rfl⟩ | ⟨b,hb,rfl⟩
      · exact .inl ⟨u,rfl⟩
      · exact .inr ⟨b,hb,rfl⟩
  refine ⟨σ,M,nn,r,k,eq,fun p => ?_⟩
  by_cases pos : p ∈ support M
  · rcases (mem_support M p).mp pos with ⟨u,rfl⟩ | ⟨b,_,rfl⟩
    · exact (f u).trans (weight_code M (.inl u)).symm
    · exact (g b).trans (weight_code M (.inr b)).symm
  · apply Eq.trans _ (absent M nn p pos).symm
    apply off
    rw [eq]
    intro hx
    obtain ⟨q,hq,im⟩ := mem_image.mp hx
    exact pos ((image_injective σ.injective im : q = p) ▸ hq)

#print axioms transport
end Stars15.Grid
