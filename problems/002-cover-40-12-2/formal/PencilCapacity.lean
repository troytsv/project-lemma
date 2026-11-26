import PencilLoads

namespace CoverForty.PencilRows
open Finset Incidence

def petalBlocks : Finset Block := univ.image (fun q : Fin 4 × Fin 3 => petal q.1 q.2)

def petalDegree (B : Blocks) (x : Point) := (row B x ∩ petalBlocks).card

private theorem word_subset (w : Word) : wordRow w ⊆ petalBlocks := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem (fun q : Fin 4 × Fin 3 => petal q.1 q.2) (mem_univ (j,w j))

/-- Even higher-rank center points must occupy at least two petal coordinates.
One petal symbol meets at most seven low words, and there are at least eight. -/
theorem every_point_two_petals {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (rays : ∀ j, row B (anch j) = ray j)
    (x : Point) : 2 ≤ petalDegree B x := by
  classical
  let W := low B \ B 0
  obtain ⟨size,words,rows,_⟩ := physical_words cap cov anch rays
  change 8 ≤ W.card at size
  have some (y : ↥W) : ∃ i ∈ row B x ∩ petalBlocks, i ∈ row B y.val := by
    obtain ⟨i,hi⟩ := card_pos.mp (positive_hits cov x y.val)
    obtain ⟨hx,hy⟩ := mem_inter.mp hi
    exact ⟨i,mem_inter.mpr ⟨hx,word_subset (words y) (rows y ▸ hy)⟩,hy⟩
  by_contra! bad
  change (row B x ∩ petalBlocks).card < 2 at bad
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨i,hi,_⟩ := some ⟨y,hy⟩
  obtain ⟨⟨j,a⟩,_,eq⟩ := mem_image.mp (mem_inter.mp hi).2
  have unique := card_le_one.mp (show (row B x ∩ petalBlocks).card ≤ 1 by omega)
  have all : W ⊆ W ∩ B (petal j a) := by
    intro z hz
    obtain ⟨k,hk,hit⟩ := some ⟨z,hz⟩
    have same : petal j a = k := eq.trans (unique i hi k hk)
    exact mem_inter.mpr ⟨hz,(mem_filter.mp (same.symm ▸ hit : petal j a ∈ row B z)).2⟩
  have bound := (card_le_card all).trans (symbol_load_le_seven cap cov anch rays j a)
  omega

theorem outside_contains_word {B : Blocks} (cov : L14.CoversPairs B)
    (anch : Fin 4 → Point) (rays : ∀ j, row B (anch j) = ray j)
    (x : Point) (outside : x ∉ B 0) : ∃ w, wordRow w ⊆ row B x ∩ petalBlocks := by
  have hits (j : Fin 4) : ∃ s, petal j s ∈ row B x := by
    obtain ⟨i,hi⟩ := card_pos.mp (positive_hits cov (anch j) x)
    obtain ⟨left,right⟩ := mem_inter.mp hi
    rw [rays,ray] at left
    rcases mem_insert.mp left with rfl | other
    · exact (outside (mem_filter.mp right).2).elim
    · obtain ⟨s,_,rfl⟩ := mem_image.mp other
      exact ⟨s,right⟩
  choose w hw using hits
  refine ⟨w,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_inter.mpr ⟨hw j,word_subset w hi⟩

theorem word_size (w : Word) : (wordRow w).card = 4 := by
  rw [wordRow,card_image_of_injective _ (by
    intro a b h
    exact congrArg Prod.fst (@petal_inj (a,w a) (b,w b) h))]
  decide

/-- Each point outside the center must hit the four disjoint petals. -/
theorem outside_four_petals {B : Blocks} (cov : L14.CoversPairs B)
    (anch : Fin 4 → Point) (rays : ∀ j, row B (anch j) = ray j)
    (x : Point) (outside : x ∉ B 0) : 4 ≤ petalDegree B x := by
  obtain ⟨w,sub⟩ := outside_contains_word cov anch rays x outside
  exact word_size w ▸ card_le_card sub

#print axioms every_point_two_petals
end CoverForty.PencilRows
