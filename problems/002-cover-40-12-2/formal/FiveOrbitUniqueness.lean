import FiveOrbitTransport
namespace CoverForty.FiveOrbit
open Finset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem markedFunctions_complete : ∀ f : Line → Line,
    (∀ i, (f i).val < 2 ↔ i.val < 2) → Function.Injective f →
    ∃ σ ∈ markedPermutations, ∀ i, σ i = f i := by
  unfold Function.Injective
  decide +kernel

theorem markedPermutations_complete (σ : Equiv.Perm Line)
    (h : ∀ i, (σ i).val < 2 ↔ i.val < 2) : σ ∈ markedPermutations := by
  obtain ⟨τ,hτ,eq⟩ := markedFunctions_complete σ h σ.injective
  have same : τ = σ := Equiv.ext eq
  exact same ▸ hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem representatives_irredundant : ∀ R ∈ representatives, ∀ S ∈ representatives,
    ∀ σ ∈ markedPermutations,
    (shared (decode R)).map (Equiv.finsetCongr σ).toEmbedding = shared (decode S) →
    ∀ i, R i = S i := by decide +kernel

#print axioms markedPermutations_complete
#print axioms representatives_irredundant


theorem representatives_length : representatives.length = 9 := by decide +kernel

theorem representative_masks_distinct :
    representatives.Pairwise (fun R S => ∃ i, R i ≠ S i) := by decide +kernel

theorem relabel_coords_preserves_shared {L R : Lines} (τ : Equiv.Perm Coord)
    (h : ∀ i, (L i).map τ.toEmbedding = R i) : shared L = shared R := by
  have col (c : Coord) : columnPattern R (τ c) = columnPattern L c := by
    ext i
    simp only [mem_columnPattern,← h i]
    simp
  ext s
  simp only [shared,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨c,sz,eq⟩
    exact ⟨τ c,by rw [col]; exact sz,(col c).trans eq⟩
  · rintro ⟨d,sz,eq⟩
    obtain ⟨c,rfl⟩ := τ.surjective d
    rw [col] at sz eq
    exact ⟨c,sz,eq⟩

/-- A marked line relabeling and coordinate relabeling cannot identify two
different checkpoint representatives. -/
theorem representatives_unique {R S : Line → Nat} (hR : R ∈ representatives)
    (hS : S ∈ representatives) (σ : Equiv.Perm Line)
    (marked : ∀ i, (σ i).val < 2 ↔ i.val < 2)
    (τ : Equiv.Perm Coord)
    (h : ∀ i, (decode R i).map τ.toEmbedding = decode S (σ i)) : R = S := by
  have same : shared (permuteLines σ (decode R)) = shared (decode S) := by
    apply relabel_coords_preserves_shared τ
    intro i
    simpa [permuteLines] using h (σ.symm i)
  rw [permute_shared] at same
  exact funext (representatives_irredundant R hR S hS σ
    (markedPermutations_complete σ marked) same)

#print axioms representatives_unique

end CoverForty.FiveOrbit
