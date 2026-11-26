import SixPackingLeaf

namespace CoverForty.PencilRows
open Finset Incidence SmallCore

def petal (j : Fin 4) (s : Fin 3) : Block := ⟨1 + 3*j.val + s.val,by omega⟩

theorem petal_inj : Function.Injective (fun t : Fin 4 × Fin 3 => petal t.1 t.2) := by
  unfold Function.Injective
  decide +kernel

abbrev Word := Fin 4 → Fin 3

def wordRow (w : Word) : Finset Block := univ.image fun j => petal j (w j)

def ray (j : Fin 4) : Finset Block := insert 0 (univ.image (petal j))

theorem concrete_rays (j : Fin 4) : ray j = BranchPrice.maskRow (![15,113,897,7169] j) := by
  revert j
  decide +kernel

private theorem lifted_inj (w : Word) : Function.Injective (fun j => petal j (w j)) := by
  intro a b h
  exact congrArg Prod.fst (@petal_inj (a,w a) (b,w b) h)

theorem word_hits_iff (w v : Word) : (wordRow w ∩ wordRow v).Nonempty ↔ ∃ j, w j = v j := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_inter.mp hi).1
    obtain ⟨k,_,hk⟩ := mem_image.mp (mem_inter.mp hi).2
    have h := @petal_inj (j,w j) (k,v k) (hj.trans hk.symm)
    obtain rfl : j = k := congrArg Prod.fst h
    exact ⟨j,congrArg Prod.snd h⟩
  · rintro ⟨j,h⟩
    exact ⟨petal j (w j),mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ j),
      h.symm ▸ (mem_image_of_mem (fun k => petal k (v k)) (mem_univ j))⟩⟩

/-- Outside the common block there is one symbol on every ray and no room
for either spare coordinate. The word population still counts physical points. -/
theorem physical_words {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (anch : Fin 4 → Point) (rays : ∀ j, row B (anch j) = ray j) :
    let W := low B \ B 0
    8 ≤ W.card ∧ ∃ words : ↥W → Word,
      (∀ x, row B x.val = wordRow (words x)) ∧
      ∀ x y, ∃ j, words x j = words y j := by
  classical
  let W := low B \ B 0
  have enough := (population cap cov).1
  have split := card_sdiff_add_card_inter (low B) (B 0)
  have used := (card_le_card (show low B ∩ B 0 ⊆ B 0 from inter_subset_right)).trans (cap 0)
  have size : 8 ≤ W.card := by change 8 ≤ (low B \ B 0).card; omega
  have existsWord (x : ↥W) : ∃ w, row B x.val = wordRow w := by
    have lowx := (mem_sdiff.mp x.property).1
    have out : (0 : Block) ∉ row B x.val := fun h => (mem_sdiff.mp x.property).2 (mem_filter.mp h).2
    have hits (j : Fin 4) : ∃ s, petal j s ∈ row B x.val := by
      obtain ⟨i,hi⟩ := card_pos.mp (positive_hits cov (anch j) x.val)
      obtain ⟨left,right⟩ := mem_inter.mp hi
      rw [rays,ray] at left
      rcases mem_insert.mp left with rfl | inside
      · exact (out right).elim
      · obtain ⟨s,_,rfl⟩ := mem_image.mp inside
        exact ⟨s,right⟩
    choose w hw using hits
    refine ⟨w,(eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact hw j
    · have rw4 : (row B x.val).card = 4 := (mem_filter.mp lowx).2
      rw [wordRow,card_image_of_injective _ (lifted_inj w),rw4]
      decide
  choose w hw using existsWord
  refine ⟨size,w,hw,?_⟩
  intro x y
  apply (word_hits_iff _ _).mp
  rw [← hw x,← hw y]
  exact card_pos.mp (positive_hits cov _ _)

#print axioms physical_words
end CoverForty.PencilRows
