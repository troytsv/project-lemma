import TripleLight
import SmallCorePrefix

/-! The light-column obstruction applies to any selected multiset of physical low rows. -/
namespace CoverForty.SmallCore
open Finset Incidence

def bothCount (L : Prefix) (i j : Block) := (L.filter fun T => i ∈ T ∧ j ∈ T).card
def commonCount (L : Prefix) (S : Mask) := (L.filter fun T => S ⊆ T).card

/-- All selected rows containing the common triple count, even when the selected
rank-four rows include repeated masks or a third distinct type on that triple. -/
theorem physical_light_prefix {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {K : Finset Point} (onlyLow : K ⊆ low B)
    {S : Mask} (three : S.card = 3) {a b : Block} (ab : a ≠ b)
    (distinct : insert a S ≠ insert b S)
    (left : insert a S ∈ prefixRows B K) (right : insert b S ∈ prefixRows B K) :
    bothCount (prefixRows B K) a b = 0 ∧
    prefixLoad (prefixRows B K) a + 2 * commonCount (prefixRows B K) S ≤ 8 ∧
    prefixLoad (prefixRows B K) b + 2 * commonCount (prefixRows B K) S ≤ 8 := by
  obtain ⟨x,hx,rx⟩ : ∃ x ∈ K, row B x = insert a S := by
    simpa [prefixRows] using left
  obtain ⟨y,hy,ry⟩ : ∃ y ∈ K, row B y = insert b S := by
    simpa [prefixRows] using right
  let P := K.filter fun z => S ⊆ row B z
  have px : x ∈ P := mem_filter.mpr ⟨hx,rx ▸ subset_insert a S⟩
  have py : y ∈ P := mem_filter.mpr ⟨hy,ry ▸ subset_insert b S⟩
  have xy : x ≠ y := fun eq => distinct (rx.symm.trans (eq ▸ ry))
  have two := card_le_card (insert_subset px (singleton_subset_iff.mpr py))
  rw [card_pair xy] at two
  have pivots (i : Block) (hi : i ∈ S) : P ⊆ B i := fun _ hz =>
    (mem_filter.mp ((mem_filter.mp hz).2 hi)).2
  obtain ⟨dis,l,r⟩ := triple_light_column cap cov ab rx ry three pivots two
  have count : commonCount (prefixRows B K) S = P.card := by
    rw [commonCount,prefixRows,Multiset.filter_map,Multiset.card_map]
    rfl
  have bound (i : Block) : prefixLoad (prefixRows B K) i ≤ (low B ∩ B i).card := by
    have eq : prefixLoad (prefixRows B K) i = (K.filter fun z => i ∈ row B z).card := by
      rw [prefixLoad,prefixRows,Multiset.filter_map,Multiset.card_map]
      rfl
    rw [eq]
    exact card_le_card (fun z hz => mem_inter.mpr ⟨onlyLow (mem_filter.mp hz).1,
      (mem_filter.mp (mem_filter.mp hz).2).2⟩)
  refine ⟨?_,(Nat.add_le_add_right (bound a) _).trans (count ▸ l),
    (Nat.add_le_add_right (bound b) _).trans (count ▸ r)⟩
  have empty : (K.filter fun z => a ∈ row B z ∧ b ∈ row B z) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨zk,az,bz⟩ := mem_filter.mp hz
    exact disjoint_left.mp dis (onlyLow zk) (mem_inter.mpr ⟨(mem_filter.mp az).2,(mem_filter.mp bz).2⟩)
  rw [bothCount,prefixRows,Multiset.filter_map,Multiset.card_map]
  change (K.filter fun z => a ∈ row B z ∧ b ∈ row B z).card = 0
  rw [empty,card_empty]

#print axioms physical_light_prefix
end CoverForty.SmallCore
