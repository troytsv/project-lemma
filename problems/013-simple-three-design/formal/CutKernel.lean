import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

namespace Design16.CutKernel
open Finset

theorem four_cell_count {α : Type*} [Fintype α] [DecidableEq α]
    (B C : Finset α) (n00 n01 n10 n11 : ℕ) :
    ((univ : Finset α).powerset.filter fun S =>
      (S ∩ (Bᶜ ∩ Cᶜ)).card = n00 ∧ (S ∩ (Bᶜ ∩ C)).card = n01 ∧
      (S ∩ (B ∩ Cᶜ)).card = n10 ∧ (S ∩ (B ∩ C)).card = n11).card =
      (Bᶜ ∩ Cᶜ).card.choose n00 * ((Bᶜ ∩ C).card.choose n01 *
        ((B ∩ Cᶜ).card.choose n10 * (B ∩ C).card.choose n11)) := by
  classical
  let P := (Bᶜ ∩ Cᶜ).powersetCard n00 ×ˢ ((Bᶜ ∩ C).powersetCard n01 ×ˢ
    ((B ∩ Cᶜ).powersetCard n10 ×ˢ (B ∩ C).powersetCard n11))
  let pack (S : Finset α) :=
    (S ∩ (Bᶜ ∩ Cᶜ), S ∩ (Bᶜ ∩ C), S ∩ (B ∩ Cᶜ), S ∩ (B ∩ C))
  let unpack (U : Finset α × Finset α × Finset α × Finset α) :=
    U.1 ∪ U.2.1 ∪ U.2.2.1 ∪ U.2.2.2
  have hp (U : Finset α × Finset α × Finset α × Finset α) (hU : U ∈ P) :
      pack (unpack U) = U := by
    rcases U with ⟨u0, u1, u2, u3⟩
    simp only [P, mem_product, mem_powersetCard] at hU
    have aux (x : α) :
        (x ∈ u0 → x ∉ B ∧ x ∉ C) ∧ (x ∈ u1 → x ∉ B ∧ x ∈ C) ∧
        (x ∈ u2 → x ∈ B ∧ x ∉ C) ∧ (x ∈ u3 → x ∈ B ∧ x ∈ C) := by
      exact ⟨fun h => by simpa using hU.1.1 h, fun h => by simpa using hU.2.1.1 h,
        fun h => by simpa using hU.2.2.1.1 h, fun h => by simpa using hU.2.2.2.1 h⟩
    simp only [pack, unpack, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
      simp only [mem_inter, mem_union, mem_compl] <;> obtain ⟨_, _, _, _⟩ := aux x <;> tauto
  rw [← card_powersetCard, ← card_powersetCard, ← card_powersetCard, ← card_powersetCard,
    ← card_product, ← card_product, ← card_product]
  change _ = P.card
  apply card_bij' (fun S _ => pack S) (fun U _ => unpack U)
  · intro S hS
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hS
    simp [P, pack, mem_powersetCard, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2]
  · intro U hU
    have he := hp U hU
    simp only [P, mem_product, mem_powersetCard] at hU
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
    change (pack (unpack U)).1.card = n00 ∧ (pack (unpack U)).2.1.card = n01 ∧
      (pack (unpack U)).2.2.1.card = n10 ∧ (pack (unpack U)).2.2.2.card = n11
    rw [he]
    exact ⟨hU.1.2, hU.2.1.2, hU.2.2.1.2, hU.2.2.2.2⟩
  · intro S hS
    ext x
    simp only [unpack, pack, mem_union, mem_inter, mem_compl]
    tauto
  · intro U hU
    exact hp U hU

def orientedWeight (i j : ℕ) : ℤ :=
  match min i j, max i j with
  | 0, 0 => 176
  | 0, 1 => 21
  | 0, 3 => -8
  | 0, 7 => -78
  | 1, 1 => -12
  | 1, 6 => 5
  | _, _ => 0

abbrev Points := Finset (Fin 16)

def pairKernel (B C : Points) : ℤ :=
  ∑ S ∈ (univ : Points).powersetCard 8, orientedWeight (S ∩ B).card (S ∩ C).card

def overlapPolynomial (l : ℕ) : ℤ :=
  668 - 308 * (l : ℤ) + 68 * l.choose 2 - 12 * l.choose 3

private abbrev Profiles := ℕ × ℕ × ℕ

private def profile (B C S : Points) : Profiles :=
  ((S ∩ (Bᶜ ∩ C)).card, (S ∩ (B ∩ Cᶜ)).card, (S ∩ (B ∩ C)).card)

private def profileSize (q : Profiles) := q.1 + q.2.1 + q.2.2

private def profiles : Finset Profiles := range 9 ×ˢ (range 9 ×ˢ range 9)

private theorem split_card (S B : Points) :
    (S ∩ B).card + (S ∩ Bᶜ).card = S.card := by
  have h : S ∩ Bᶜ = S \ B := by
    ext x
    simp
  rw [h]
  exact card_inter_add_card_sdiff S B

private theorem profile_cards (B C S : Points) :
    (S ∩ B).card = (profile B C S).2.1 + (profile B C S).2.2 ∧
    (S ∩ C).card = (profile B C S).1 + (profile B C S).2.2 ∧
    S.card = (S ∩ (Bᶜ ∩ Cᶜ)).card + profileSize (profile B C S) := by
  have ha := split_card S B
  have hb := split_card (S ∩ B) C
  have hc := split_card (S ∩ C) B
  have hd := split_card (S ∩ Bᶜ) C
  simp only [inter_assoc] at hb hc hd
  rw [inter_comm C B, inter_comm C Bᶜ] at hc
  simp only [profile, profileSize]
  omega

private def coefficient (a b c d : ℕ) (q : Profiles) : ℤ :=
  if profileSize q ≤ 8 then
    ↑(a.choose (8 - profileSize q) * (b.choose q.1 * (c.choose q.2.1 * d.choose q.2.2))) *
      orientedWeight (q.2.1 + q.2.2) (q.1 + q.2.2)
  else 0

private theorem pairKernel_count (B C : Points) :
    pairKernel B C = ∑ q ∈ profiles,
      coefficient (Bᶜ ∩ Cᶜ).card (Bᶜ ∩ C).card (B ∩ Cᶜ).card (B ∩ C).card q := by
  classical
  let sides := (univ : Points).powersetCard 8
  have hm : ∀ S ∈ sides, profile B C S ∈ profiles := by
    intro S hS
    have hsc := (mem_powersetCard.mp hS).2
    have h := (profile_cards B C S).2.2
    simp only [profiles, mem_product, mem_range]
    unfold profileSize at h
    omega
  unfold pairKernel
  change (∑ S ∈ sides, _) = _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro q hq
  have hs (S : Points) (hS : S ∈ sides.filter fun S => profile B C S = q) :
      orientedWeight (S ∩ B).card (S ∩ C).card =
      orientedWeight (q.2.1 + q.2.2) (q.1 + q.2.2) := by
    have hc := profile_cards B C S
    rw [(mem_filter.mp hS).2] at hc
    rw [hc.1, hc.2.1]
  rw [sum_congr rfl hs, sum_const, nsmul_eq_mul]
  by_cases hsmall : profileSize q ≤ 8
  · simp only [coefficient, hsmall, ite_true]
    have hf : (sides.filter fun S => profile B C S = q) =
        ((univ : Points).powerset.filter fun S =>
          (S ∩ (Bᶜ ∩ Cᶜ)).card = 8 - profileSize q ∧ (S ∩ (Bᶜ ∩ C)).card = q.1 ∧
          (S ∩ (B ∩ Cᶜ)).card = q.2.1 ∧ (S ∩ (B ∩ C)).card = q.2.2) := by
      ext S
      have hc := (profile_cards B C S).2.2
      simp only [sides, mem_filter, mem_powerset, mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨hS, hq⟩
        rw [hq, hS] at hc
        refine ⟨by omega, ?_⟩
        cases q with
        | mk i jk =>
          rcases jk with ⟨j,k⟩
          simpa only [profile, Prod.mk.injEq] using hq
      · rintro ⟨h00, h01, h10, h11⟩
        have he : profile B C S = q := by
          rcases q with ⟨i,j,k⟩
          exact Prod.ext h01 (Prod.ext h10 h11)
        rw [he, h00] at hc
        exact ⟨by omega, he⟩
    rw [hf, four_cell_count]
  · simp only [coefficient, hsmall, ite_false]
    have hf : (sides.filter fun S => profile B C S = q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      have hc := (profile_cards B C S).2.2
      rw [(mem_filter.mp hS).2, (mem_powersetCard.mp (mem_filter.mp hS).1).2] at hc
      omega
    simp [hf]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem checked_coefficients (l : ℕ) (hl : l ≤ 6) :
    (∑ q ∈ profiles, coefficient (l + 2) (7 - l) (7 - l) l q) = overlapPolynomial l := by
  interval_cases l <;> decide

theorem pairKernel_eq (B C : Points) (hB : B.card = 7) (hC : C.card = 7)
    (hne : B ≠ C) : pairKernel B C = overlapPolynomial (B ∩ C).card := by
  let l := (B ∩ C).card
  have hl : l ≤ 6 := by
    have h := card_le_card (inter_subset_left (s₁ := B) (s₂ := C))
    by_contra! hn
    have he := eq_of_subset_of_card_le (inter_subset_left (s₁ := B) (s₂ := C))
      (by change B.card ≤ l; omega)
    have hsub : B ⊆ C := he ▸ inter_subset_right
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  have h10 : (B ∩ Cᶜ).card = 7 - l := by
    have h := split_card B C
    change l + (B ∩ Cᶜ).card = B.card at h
    omega
  have h01 : (Bᶜ ∩ C).card = 7 - l := by
    have h := split_card C B
    rw [inter_comm C B, inter_comm C Bᶜ] at h
    change l + (Bᶜ ∩ C).card = C.card at h
    omega
  have h00 : (Bᶜ ∩ Cᶜ).card = l + 2 := by
    have h := split_card Bᶜ C
    rw [card_compl] at h
    simp only [Fintype.card_fin] at h
    omega
  rw [pairKernel_count, h00, h01, h10]
  exact checked_coefficients l hl

end Design16.CutKernel