import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

namespace Design16.CutAdjacency
open Finset
abbrev Points := Finset (Fin 16)

private def sevenSets (S : Points) : Finset Points :=
  S.powersetCard 7 ∪ Sᶜ.powersetCard 7

private theorem size_sevenSets (S : Points) (hS : S.card = 8) :
    (sevenSets S).card = 16 := by
  have hd : Disjoint (S.powersetCard 7) (Sᶜ.powersetCard 7) := by
    refine Finset.disjoint_left.mpr fun U hU hU' => ?_
    obtain ⟨x, hx⟩ := card_pos.mp (by simp [(mem_powersetCard.mp hU).2] : 0 < U.card)
    exact (mem_compl.mp ((mem_powersetCard.mp hU').1 hx)) ((mem_powersetCard.mp hU).1 hx)
  have hc : Sᶜ.card = 8 := by simp [card_compl, hS]
  rw [sevenSets, card_union_of_disjoint hd, card_powersetCard, card_powersetCard, hS, hc]
  decide

theorem shared_seven_set (cuts : Finset Points)
    (sizes : ∀ S ∈ cuts, S.card = 8)
    (many : 735 ≤ cuts.card) :
    ∃ S ∈ cuts, ∃ T ∈ cuts, S ≠ T ∧
      ∃ U : Points, U.card = 7 ∧ (U ⊆ S ∨ U ⊆ Sᶜ) ∧ (U ⊆ T ∨ U ⊆ Tᶜ) := by
  classical
  by_contra h
  have hd : (cuts : Set Points).PairwiseDisjoint sevenSets := by
    intro S hS T hT hne
    refine Finset.disjoint_left.mpr fun U hU hU' => h ?_
    have side (V : Points) (hV : U ∈ sevenSets V) :
        U.card = 7 ∧ (U ⊆ V ∨ U ⊆ Vᶜ) := by
      rcases mem_union.mp hV with hV | hV
      · exact ⟨(mem_powersetCard.mp hV).2, Or.inl (mem_powersetCard.mp hV).1⟩
      · exact ⟨(mem_powersetCard.mp hV).2, Or.inr (mem_powersetCard.mp hV).1⟩
    exact ⟨S, hS, T, hT, hne, U, (side S hU).1, (side S hU).2, (side T hU').2⟩
  have hsub : cuts.biUnion sevenSets ⊆ (univ : Points).powersetCard 7 := by
    intro U hU
    obtain ⟨S, _, hS⟩ := mem_biUnion.mp hU
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_union.mp hS).elim
      (fun h => (mem_powersetCard.mp h).2) (fun h => (mem_powersetCard.mp h).2)⟩
  have hc := card_le_card hsub
  rw [card_biUnion hd, card_powersetCard] at hc
  have hs : (∑ S ∈ cuts, (sevenSets S).card) = cuts.card * 16 := by
    rw [sum_congr rfl (fun S hS => size_sevenSets S (sizes S hS))]
    simp
  rw [hs] at hc
  have hu : (univ : Points).card.choose 7 = 11440 := by decide
  omega


theorem adjacent_bisections (cuts : Finset Points)
    (sizes : ∀ S ∈ cuts, S.card = 8)
    (root : ∀ S ∈ cuts, (0 : Fin 16) ∈ S)
    (many : 735 ≤ cuts.card) :
    ∃ S ∈ cuts, ∃ T ∈ cuts, S ≠ T ∧
      ((S ∩ T).card = 7 ∨ (S ∩ Tᶜ).card = 7) := by
  obtain ⟨S, hS, T, hT, hne, U, hU, hUS, hUT⟩ := shared_seven_set cuts sizes many
  have card_flip (V : Points) (hV : V ∈ cuts) : Vᶜ.card = 8 := by
    simp [card_compl, sizes V hV]
  have only7 (A B : Points) (ha : A.card = 8) (hb : B.card = 8)
      (hne' : A ≠ B) (hua : U ⊆ A) (hub : U ⊆ B) : (A ∩ B).card = 7 := by
    have low := card_le_card (show U ⊆ A ∩ B from fun _ hx => mem_inter.mpr ⟨hua hx, hub hx⟩)
    have high : (A ∩ B).card < A.card := by
      apply card_lt_card
      apply ssubset_iff_subset_ne.mpr
      refine ⟨inter_subset_left, fun he => hne' ?_⟩
      apply eq_of_subset_of_card_le
      · exact he ▸ inter_subset_right
      · omega
    omega
  have cross : S ≠ Tᶜ := fun he => (mem_compl.mp (he ▸ root S hS)) (root T hT)
  have cross' : Sᶜ ≠ T := fun he => (mem_compl.mp (he.symm ▸ root T hT)) (root S hS)
  refine ⟨S,hS,T,hT,hne,?_⟩
  rcases hUS with hUS | hUS <;> rcases hUT with hUT | hUT
  · exact Or.inl (only7 S T (sizes S hS) (sizes T hT) hne hUS hUT)
  · exact Or.inr (only7 S Tᶜ (sizes S hS) (card_flip T hT) cross hUS hUT)
  · have h := only7 Sᶜ T (card_flip S hS) (sizes T hT) cross' hUS hUT
    have e : (Sᶜ ∩ T).card = (S ∩ Tᶜ).card := by
      rw [inter_comm Sᶜ T, ← sdiff_eq_inter_compl, ← sdiff_eq_inter_compl,
        card_sdiff, card_sdiff, inter_comm T S, sizes T hT, sizes S hS]
    exact Or.inr (e ▸ h)
  · have h := only7 Sᶜ Tᶜ (card_flip S hS) (card_flip T hT)
      (fun he => hne (compl_injective he)) hUS hUT
    have e : (Sᶜ ∩ Tᶜ).card = (S ∩ T).card := by
      rw [← compl_union, card_compl]
      have hu := card_union_add_card_inter S T
      simp only [Fintype.card_fin]
      have hS8 := sizes S hS
      have hT8 := sizes T hT
      omega
    exact Or.inl (e ▸ h)
end Design16.CutAdjacency
