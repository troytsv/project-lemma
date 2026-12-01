import ArbitraryCycle
import FiveLinks

namespace Design13.Links
open Finset

/-- Four-sets disjoint from C for which every incident block meets C. -/
def meetingRows {X : Type*} [Fintype X] [DecidableEq X]
    (D : Finset (Finset X)) (C : Finset X) : Finset (Finset X) :=
  ((univ : Finset X).powersetCard 4).filter fun Q =>
    Disjoint C Q ∧ ∀ B ∈ D, Q ⊆ B → ¬Disjoint C B

/-- Transfer the thirteen-point counting identity to arbitrary labels. -/
theorem few_disjoint {X : Type*} [Fintype X] [DecidableEq X] (hx : Fintype.card X = 13)
    (D : Finset (Finset X)) (hd : IsFourBlockDesign D) (C : Finset X) (hc : C.card = 5) :
    (D.filter (fun B => Disjoint C B)).card ≤ 6 := by
  let e := Fintype.equivFinOfCardEq hx
  have he := disjoint_plus_containing (D.map e.finsetCongr.toEmbedding)
    (transport_design e D hd) (C.map e.toEmbedding) (by simpa using hc)
  have le := Nat.le.intro he
  rw [filter_map, card_map] at le
  simpa [Function.comp_def, Equiv.finsetCongr_apply] using le

theorem transfer_eight_bound
    (eight : ∀ E : Finset (Finset (Fin 8)), (∀ B ∈ E, B.card = 6) → E.card ≤ 6 →
      6 ≤ (((univ : Finset (Fin 8)).powersetCard 4).filter (fun Q => ∀ B ∈ E, ¬ Q ⊆ B)).card)
    {X : Type*} [Fintype X] [DecidableEq X] (hx : Fintype.card X = 13)
    (D : Finset (Finset X)) (hd : IsFourBlockDesign D) (C : Finset X) (hc : C.card = 5) :
    6 ≤ (meetingRows D C).card := by
  classical
  let F := (univ : Finset X) \ C
  have hf : F.card = 8 := by simp [F, card_sdiff_of_subset (subset_univ C), hx, hc]
  let iso : Fin 8 ≃ ↥F := (Fintype.equivFinOfCardEq (by simpa using hf)).symm
  let e : Fin 8 ↪ X := iso.toEmbedding.trans (Function.Embedding.subtype _)
  have inF (i : Fin 8) : e i ∈ F := (iso i).prop
  have ontoF (x : X) (h : x ∈ F) : ∃ i, e i = x := by
    exact ⟨iso.symm ⟨x,h⟩, congrArg Subtype.val (iso.apply_symm_apply _)⟩
  have disMap (S : Finset (Fin 8)) : Disjoint C (S.map e) := by
    apply disjoint_left.mpr
    intro x hC hS
    obtain ⟨i,_,rfl⟩ := mem_map.mp hS
    exact (mem_sdiff.mp (inF i)).2 hC
  let E := ((univ : Finset (Fin 8)).powersetCard 6).filter fun B => B.map e ∈ D
  have eligible : E.map (Finset.mapEmbedding e).toEmbedding ⊆ D.filter (fun B => Disjoint C B) := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_map.mp hB
    exact mem_filter.mpr ⟨(mem_filter.mp hA).2, disMap A⟩
  have small : E.card ≤ 6 := by
    have h := (card_le_card eligible).trans (few_disjoint hx D hd C hc)
    simpa using h
  have six : ∀ B ∈ E, B.card = 6 := fun B h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  let W := ((univ : Finset (Fin 8)).powersetCard 4).filter (fun Q => ∀ B ∈ E, ¬ Q ⊆ B)
  have enough : 6 ≤ W.card := eight E six small
  have witness : W.map (Finset.mapEmbedding e).toEmbedding ⊆ meetingRows D C := by
    intro R hR
    obtain ⟨Q,hQ,rfl⟩ := mem_map.mp hR
    obtain ⟨hq4,avoids⟩ := mem_filter.mp hQ
    change Q.map e ∈ meetingRows D C
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by simpa using (mem_powersetCard.mp hq4).2⟩,
      disMap Q, ?_⟩
    intro B hB hQB hdis
    let A := (univ : Finset (Fin 8)).filter fun i => e i ∈ B
    have eqB : A.map e = B := by
      ext x
      constructor
      · intro ht
        obtain ⟨i,hi,rfl⟩ := mem_map.mp ht
        exact (mem_filter.mp hi).2
      · intro hxB
        have hxF : x ∈ F := mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp hdis h hxB⟩
        obtain ⟨i,rfl⟩ := ontoF x hxF
        exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hxB⟩, rfl⟩
    have hAE : A ∈ E := by
      have ha : A.card = 6 := by simpa [← eqB] using hd.1 _ hB
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ha⟩, eqB ▸ hB⟩
    apply avoids A hAE
    exact (Finset.map_subset_map (f:=e)).mp (by simpa [eqB] using hQB)
  have bound := card_le_card witness
  simpa using enough.trans (by simpa using bound : W.card ≤ (meetingRows D C).card)

end Design13.Links
