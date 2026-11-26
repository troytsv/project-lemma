import SevenBound

namespace CoverForty.Incidence
open Finset ElevenCore

/-- A block can be filled without changing its membership on any protected set
of at most 28 points. The same protected set may be used for all fifteen blocks. -/
theorem pad_away {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (P : Finset Point) (small : P.card ≤ 28) :
    ∃ D : Blocks, (∀ i, (D i).card = 12) ∧ L14.CoversPairs D ∧
      (∀ i, B i ⊆ D i) ∧ ∀ x ∈ P, row D x = row B x := by
  classical
  let outside : Finset Point := univ \ P
  have enough : 12 ≤ outside.card := by
    rw [show outside = univ \ P from rfl,card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ,Fintype.card_fin]
    omega
  have make (i : Block) := exists_subsuperset_card_eq (s := B i) (t := B i ∪ outside)
    (subset_union_left) (cap i) (enough.trans (card_le_card subset_union_right))
  choose D grows allowed size using make
  refine ⟨D,size,?_,grows,?_⟩
  · intro x y ne
    obtain ⟨i,hx,hy⟩ := cov x y ne
    exact ⟨i,grows i hx,grows i hy⟩
  · intro x hx
    ext i
    simp only [row,mem_filter,mem_univ,true_and]
    exact ⟨fun hi => (mem_union.mp (allowed i hi)).resolve_right
      (fun bad => (mem_sdiff.mp bad).2 hx),fun hi => grows i hi⟩

/-- Protecting two actual points for each original doubled type preserves
every such type during padding. The filled cover may contain additional ones. -/
theorem pad_preserving_doubled {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) :
    ∃ D : Blocks, (∀ i, (D i).card = 12) ∧ L14.CoversPairs D ∧
      (∀ i, B i ⊆ D i) ∧ doubledTypes B ⊆ doubledTypes D := by
  classical
  let S := doubledTypes B
  have witnesses (t : ↥S) := (mem_doubledTypes.mp t.property).2
  choose x y ne rx ry using witnesses
  let P := (univ.image x) ∪ (univ.image y)
  have size : P.card ≤ 2 * S.card := by
    calc P.card ≤ (univ.image x).card + (univ.image y).card := card_union_le ..
         _ ≤ (univ : Finset ↥S).card + univ.card := Nat.add_le_add card_image_le card_image_le
         _ = _ := by simp [two_mul]
  have bound : S.card ≤ 6 := CoreExtend.doubled_types_le_six cap cov
  obtain ⟨D,full,covered,grows,same⟩ := pad_away cap cov P (by omega)
  refine ⟨D,full,covered,grows,?_⟩
  intro T hT
  let t : ↥S := ⟨T,hT⟩
  have hx : x t ∈ P := mem_union_left _ (mem_image_of_mem _ (mem_univ t))
  have hy : y t ∈ P := mem_union_right _ (mem_image_of_mem _ (mem_univ t))
  exact mem_doubledTypes.mpr ⟨(mem_doubledTypes.mp hT).1,x t,y t,ne t,
    (same _ hx).trans (rx t),(same _ hy).trans (ry t)⟩

#print axioms pad_preserving_doubled
end CoverForty.Incidence
