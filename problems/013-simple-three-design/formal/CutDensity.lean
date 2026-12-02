import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

namespace Design16.CutDensity
open Finset
abbrev Points := Finset (Fin 16)

def sevenSets (S : Points) : Finset Points :=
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

private theorem flip_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    (∑ a ∈ L, (R.filter (p a)).card) = ∑ b ∈ R, (L.filter (fun a => p a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem incidence_excess {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (f : α → Finset β) (sub : ∀ a ∈ L, f a ⊆ R) :
    2 * (∑ a ∈ L, (f a).card) ≤
      2 * R.card + ∑ p ∈ L.offDiag, (f p.1 ∩ f p.2).card := by
  let fibers := fun b => L.filter (fun a => b ∈ f a)
  have hfirst : (∑ a ∈ L, (f a).card) = ∑ b ∈ R, (fibers b).card := by
    rw [← flip_sum L R (fun a b => b ∈ f a)]
    apply sum_congr rfl
    intro a ha
    congr 1
    ext b
    simp only [mem_filter]
    exact ⟨fun h => ⟨sub _ ha h,h⟩, fun h => h.2⟩
  have hsecond :
      (∑ p ∈ L.offDiag, (f p.1 ∩ f p.2).card) = ∑ b ∈ R, (fibers b).offDiag.card := by
    calc
      _ = ∑ p ∈ L.offDiag, (R.filter (fun b => b ∈ f p.1 ∧ b ∈ f p.2)).card := by
        apply sum_congr rfl
        intro p hp
        congr 1
        ext b
        simp only [mem_filter, mem_inter]
        exact ⟨fun h => ⟨sub _ (mem_offDiag.mp hp).1 h.1,h⟩, fun h => h.2⟩
      _ = ∑ b ∈ R, (L.offDiag.filter (fun p => b ∈ f p.1 ∧ b ∈ f p.2)).card :=
        flip_sum _ _ _
      _ = _ := by
        apply sum_congr rfl
        intro b _
        congr 1
        ext p
        simp only [fibers, mem_filter, mem_offDiag]
        tauto
  have hterm (b : β) : 2 * (fibers b).card ≤ 2 + (fibers b).offDiag.card := by
    rw [offDiag_card]
    let m := (fibers b).card
    change 2*m ≤ 2 + (m*m-m)
    by_cases h : m ≤ 1
    · omega
    · have h2 : 2 ≤ m := by omega
      have hm := Nat.mul_le_mul_right (m-1) h2
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hm
      simp only [mul_one] at hm
      omega
  have hc : 2 * R.card = ∑ _ ∈ R, (2 : ℕ) := by simp [mul_comm]
  rw [hfirst, hsecond, mul_sum, hc, ← sum_add_distrib]
  exact sum_le_sum (fun b _ => hterm b)

private theorem overlap_small (S T : Points) (hS : S.card = 8) (hT : T.card = 8)
    (s0 : (0 : Fin 16) ∈ S) (t0 : (0 : Fin 16) ∈ T) (hne : S ≠ T) :
    (sevenSets S ∩ sevenSets T).card ≤
      if (S ∩ T).card = 7 ∨ (S ∩ Tᶜ).card = 7 then 2 else 0 := by
  have geom4 :
      sevenSets S ∩ sevenSets T =
        ((S ∩ T).powersetCard 7 ∪ (Sᶜ ∩ Tᶜ).powersetCard 7) ∪
        ((S ∩ Tᶜ).powersetCard 7 ∪ (Sᶜ ∩ T).powersetCard 7) := by
    ext U
    simp only [sevenSets, mem_inter, mem_union, mem_powersetCard]
    have aux (A B : Points) : U ⊆ A ∩ B ↔ U ⊆ A ∧ U ⊆ B := by
      exact ⟨fun h => ⟨fun x hx => (mem_inter.mp (h hx)).1, fun x hx => (mem_inter.mp (h hx)).2⟩,
        fun h x hx => mem_inter.mpr ⟨h.1 hx,h.2 hx⟩⟩
    simp only [aux]
    tauto
  have eqCross : (Sᶜ ∩ T).card = (S ∩ Tᶜ).card := by
    rw [inter_comm Sᶜ T, ← sdiff_eq_inter_compl, ← sdiff_eq_inter_compl,
      card_sdiff, card_sdiff, inter_comm T S, hS, hT]
  have eqParallel : (Sᶜ ∩ Tᶜ).card = (S ∩ T).card := by
    rw [← compl_union, card_compl]
    have hu := card_union_add_card_inter S T
    simp only [Fintype.card_fin]
    omega
  have add8 : (S ∩ T).card + (S ∩ Tᶜ).card = 8 := by
    rw [← sdiff_eq_inter_compl, card_inter_add_card_sdiff, hS]
  have pos : 0 < (S ∩ T).card := card_pos.mpr ⟨0,mem_inter.mpr ⟨s0,t0⟩⟩
  have lt8 : (S ∩ T).card < 8 := by
    rw [← hS]
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun he => hne ?_⟩
    apply eq_of_subset_of_card_le
    · exact he ▸ inter_subset_right
    · omega
  have ch (n : ℕ) (hn : n ≤ 7) : n.choose 7 = if n = 7 then 1 else 0 := by
    by_cases e : n = 7
    · simp [e]
    · simp [e, Nat.choose_eq_zero_of_lt (by omega : n < 7)]
  rw [geom4]
  calc
    _ ≤ ((S ∩ T).powersetCard 7).card + ((Sᶜ ∩ Tᶜ).powersetCard 7).card +
        (((S ∩ Tᶜ).powersetCard 7).card + ((Sᶜ ∩ T).powersetCard 7).card) :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
    _ ≤ _ := by
      simp only [card_powersetCard, eqCross, eqParallel, ch _ (by omega : (S ∩ T).card ≤ 7),
        ch _ (by omega : (S ∩ Tᶜ).card ≤ 7)]
      split_ifs <;> omega

theorem physical_adjacent_density (cuts omitted : Finset Points)
    (sizes : ∀ S ∈ cuts, S.card = 8)
    (root : ∀ S ∈ cuts, (0 : Fin 16) ∈ S)
    (many : 735 ≤ cuts.card) (omsize : ∀ U ∈ omitted, U.card = 7)
    (omcount : 80 ≤ omitted.card)
    (avoids : ∀ S ∈ cuts, ∀ U ∈ omitted, ¬ (U ⊆ S ∨ U ⊆ Sᶜ)) :
    400 ≤ (cuts.offDiag.filter (fun p =>
      (p.1 ∩ p.2).card = 7 ∨ (p.1 ∩ p.2ᶜ).card = 7)).card := by
  let R := (univ : Points).powersetCard 7 \ omitted
  have omitSub : omitted ⊆ (univ : Points).powersetCard 7 := fun U hU =>
    mem_powersetCard.mpr ⟨subset_univ _,omsize U hU⟩
  have rcard : R.card ≤ 11360 := by
    have rsize : R.card = 11440 - omitted.card := by
      dsimp [R]
      rw [card_sdiff_of_subset omitSub, card_powersetCard]
      have hu : (univ : Points).card.choose 7 = 11440 := by decide
      rw [hu]
    omega
  have sub : ∀ S ∈ cuts, sevenSets S ⊆ R := by
    intro S hS U hU
    have hp : U.card = 7 ∧ (U ⊆ S ∨ U ⊆ Sᶜ) := by
      rcases mem_union.mp hU with hU | hU
      · exact ⟨(mem_powersetCard.mp hU).2, Or.inl (mem_powersetCard.mp hU).1⟩
      · exact ⟨(mem_powersetCard.mp hU).2, Or.inr (mem_powersetCard.mp hU).1⟩
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hp.1⟩, fun hu => avoids S hS U hu hp.2⟩
  have hsum := incidence_excess cuts R sevenSets sub
  have sums : (∑ a ∈ cuts, (sevenSets a).card) = cuts.card * 16 := by
    rw [sum_congr rfl (fun S hS => size_sevenSets S (sizes S hS))]
    simp
  rw [sums] at hsum
  have hpair : (∑ p ∈ cuts.offDiag, (sevenSets p.1 ∩ sevenSets p.2).card) ≤
      2 * (cuts.offDiag.filter (fun p =>
        (p.1 ∩ p.2).card = 7 ∨ (p.1 ∩ p.2ᶜ).card = 7)).card := by
    rw [card_eq_sum_ones, mul_sum, sum_filter]
    exact sum_le_sum (fun p hp => by
      obtain ⟨h1,h2,hne⟩ := mem_offDiag.mp hp
      simpa using overlap_small p.1 p.2 (sizes _ h1) (sizes _ h2) (root _ h1) (root _ h2) hne)
  omega
end Design16.CutDensity
