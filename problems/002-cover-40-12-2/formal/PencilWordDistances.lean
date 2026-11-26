import PencilWordFamily
import TripleLight

namespace CoverForty.PencilRows
open Finset Incidence

/-- Distinct exterior low words on four physical rays agree in one or two coordinates. -/
theorem pencil_word_agreements {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j)
    {w v : Word} (hw : w ∈ lowWords B) (hv : v ∈ lowWords B) (ne : w ≠ v) :
    (univ.filter fun j => w j = v j).card = 1 ∨
      (univ.filter fun j => w j = v j).card = 2 := by
  let T := univ.filter fun j => w j = v j
  obtain ⟨i,hi⟩ := low_words_intersect cov w hw v hv
  have pos : 0 < T.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ v j := by
    by_contra! eq
    exact ne (funext eq)
  have Tsub : T ⊆ univ.erase j := by
    intro k hk
    exact mem_erase.mpr ⟨fun e => hj (e ▸ (mem_filter.mp hk).2),mem_univ _⟩
  have eraseCard : (univ.erase j).card = 3 := by simp
  have upper := (card_le_card Tsub).trans eraseCard.le
  by_contra! bad
  change T.card ≠ 1 ∧ T.card ≠ 2 at bad
  have three : T.card = 3 := by omega
  have all : T = univ.erase j := eq_of_subset_of_card_le Tsub (by rw [three,eraseCard])
  let S := T.image (fun k => petal k (w k))
  have same : S = T.image (fun k => petal k (v k)) := by
    apply image_congr
    intro k hk
    change petal k (w k) = petal k (v k)
    rw [(mem_filter.mp hk).2]
  have Scard : S.card = 3 := by
    change (T.image fun k => petal k (w k)).card = 3
    rw [card_image_of_injective,three]
    intro a b e
    exact congrArg Prod.fst (@petal_inj (a,w a) (b,w b) e)
  have split (u : Word) : wordRow u = insert (petal j (u j))
      (T.image fun k => petal k (u k)) := by
    let f := fun k => petal k (u k)
    change univ.image f = insert (f j) (T.image f)
    rw [all,← image_insert,insert_erase (mem_univ j)]
  obtain ⟨x,_,rx⟩ := word_mem.mp hw
  obtain ⟨y,_,ry⟩ := word_mem.mp hv
  have xy : x ≠ y := by
    intro eq
    exact ne (wordRow_inj (rx.symm.trans (eq ▸ ry)))
  have ab : petal j (w j) ≠ petal j (v j) := fun e =>
    hj (congrArg Prod.snd (@petal_inj (j,w j) (j,v j) e))
  have pivots : ∀ p ∈ S, ({x,y} : Finset Point) ⊆ B p := by
    intro p hp z hz
    have inword (u : Word) (eq : S = T.image (fun k => petal k (u k))) :
        p ∈ wordRow u := by
      rw [split u,← eq]
      exact mem_insert_of_mem hp
    rcases mem_insert.mp hz with rfl | hz
    · have h : p ∈ row B z := rx ▸ inword w rfl
      exact (mem_filter.mp h).2
    · obtain rfl := mem_singleton.mp hz
      have h : p ∈ row B z := ry ▸ inword v same
      exact (mem_filter.mp h).2
  have dis := (triple_light_column cap cov ab (rx.trans (split w))
    (ry.trans ((split v).trans (congrArg (insert (petal j (v j))) same.symm)))
    Scard pivots (by rw [card_pair xy])).1
  have lowAnchor : anch j ∈ low B := by
    have card : ∀ k, (ray k).card = 4 := by decide +kernel
    exact mem_filter.mpr ⟨mem_univ _,by rw [rank,ar,card]⟩
  have anchorPetal (s : Fin 3) : anch j ∈ B (petal j s) := by
    have inside : petal j s ∈ ray j := mem_insert_of_mem (mem_image_of_mem _ (mem_univ s))
    have h : petal j s ∈ row B (anch j) := ar j ▸ inside
    exact (mem_filter.mp h).2
  exact disjoint_left.mp dis lowAnchor (mem_inter.mpr ⟨anchorPetal _,anchorPetal _⟩)

#print axioms pencil_word_agreements
end CoverForty.PencilRows
