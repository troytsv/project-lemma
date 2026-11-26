import TenCatalogue

/-! Every admissible forty-point covering has a singleton rank-four type. -/

namespace CoverForty

open Finset Incidence

/-- Some rank-four point is the unique physical point with its membership pattern. -/
theorem exists_singleton_low {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) : ∃ x, rank B x = 4 ∧
      ∀ y, row B y = row B x → y = x := by
  classical
  by_contra! none
  let D := ElevenCore.doubledTypes B
  let w (T : Finset Block) := (univ.filter fun x => row B x = T).card
  have wbound (T : Finset Block) (hT : T ∈ D) : w T ≤ 2 := by
    obtain ⟨four, x, _, _, hx, _⟩ := ElevenCore.mem_doubledTypes.mp hT
    have h := multiplicity_le_two cap cover x (show rank B x = 4 by simpa [rank, hx] using four)
    simpa [w, hx] using h
  have sub : low B ⊆ univ.filter (fun x => row B x ∈ D) := by
    intro x hx
    have four := (mem_filter.mp hx).2
    obtain ⟨y, hy, ne⟩ := none x four
    exact mem_filter.mpr ⟨mem_univ _, ElevenCore.mem_doubledTypes.mpr ⟨four, x, y, ne.symm, rfl, hy⟩⟩
  have population' := (population cap cover).1
  have dBound : D.card ≤ 9 := TenCatalogue.doubled_types_le_nine cap cover
  have total : ∑ T ∈ D, w T = (univ.filter fun x => row B x ∈ D).card :=
    sum_card_fiberwise_eq_card_filter univ D (row B)
  have count := sum_le_sum wbound
  simp only [sum_const, smul_eq_mul] at count
  have := card_le_card sub
  omega

#print axioms exists_singleton_low

end CoverForty
