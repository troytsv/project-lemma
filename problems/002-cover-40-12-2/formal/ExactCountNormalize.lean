import CoreExtendPhysical
import CoreExtend7
import RelabelCover
import GradedSeven

namespace CoverForty.CoreExtend
open Finset Incidence

theorem relabel_doubled_card (B : Blocks) (τ : Equiv.Perm Block) :
    (ElevenCore.doubledTypes (relabel B τ)).card = (ElevenCore.doubledTypes B).card := by
  classical
  have sets : ElevenCore.doubledTypes (relabel B τ) =
      (ElevenCore.doubledTypes B).image (Finset.map τ.toEmbedding) := by
    ext T
    constructor
    · intro ht
      obtain ⟨four,x,y,ne,ex,ey⟩ := ElevenCore.mem_doubledTypes.mp ht
      rw [relabel_row] at ex ey
      have same := Finset.map_injective τ.toEmbedding (ey.trans ex.symm)
      have sz := congrArg Finset.card ex
      simp only [card_map,four] at sz
      exact mem_image.mpr ⟨row B x,ElevenCore.mem_doubledTypes.mpr
        ⟨sz,x,y,ne,rfl,same⟩,ex⟩
    · intro ht
      obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
      obtain ⟨four,x,y,ne,ex,ey⟩ := ElevenCore.mem_doubledTypes.mp hs
      exact ElevenCore.mem_doubledTypes.mpr ⟨by simpa using four,x,y,ne,
        by rw [relabel_row,ex],by rw [relabel_row,ey]⟩
  rw [sets,card_image_of_injective _ (Finset.map_injective τ.toEmbedding)]

/-- Normalize all doubled types while preserving their exact physical count. -/
theorem exact_count_normalizes {n : ℕ} {catalogue : List (Masks n)} (checked : complete catalogue)
    {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (count : (ElevenCore.doubledTypes B).card = n) :
    ∃ R ∈ catalogue, ∃ D : Blocks, (∀ i, (D i).card ≤ 12) ∧ L14.CoversPairs D ∧
      (ElevenCore.doubledTypes D).card = n ∧ ∃ slots : Fin n × Bool ↪ Point,
        ∀ j c, row D (slots (j,c)) = decode R j := by
  obtain ⟨R,mem,τ,slots,align,_⟩ := doubled_set_normalizes checked cap cov (Subset.rfl) count
  exact ⟨R,mem,relabel B τ,(fun i => cap (τ.symm i)),relabel_cov cov τ,
    (relabel_doubled_card B τ).trans count,slots,fun j c => (relabel_row B τ _).trans (align j c)⟩

theorem full_exact_count_normalizes {n : ℕ} {catalogue : List (Masks n)} (checked : complete catalogue)
    {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (count : (ElevenCore.doubledTypes B).card = n) :
    ∃ R ∈ catalogue, ∃ τ : Equiv.Perm Block,
      ∃ slots : Fin n × Bool ↪ Point, ∀ j c, row (relabel B τ) (slots (j,c)) = decode R j := by
  obtain ⟨R,mem,τ,slots,align,_⟩ := doubled_set_normalizes checked (fun i => (full i).le) cov Subset.rfl count
  exact ⟨R,mem,τ,slots,fun j c => (relabel_row B τ _).trans (align j c)⟩

#print axioms exact_count_normalizes
end CoverForty.CoreExtend
