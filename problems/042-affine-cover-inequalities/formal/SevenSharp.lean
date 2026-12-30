import SevenBase

namespace CriticalJoin.Uniform
open Finset Seven
set_option autoImplicit false

/-- The seven rows have a cover of size three and a fractional minimum of 7/4.
Both optima concern exactly these seven available sets. -/
theorem sharp_cover :
    ∃ F : Fin 7 → Finset (Fin 7), Function.Injective F ∧
      (∀ i, (F i).card = 4) ∧
      (∀ a, (univ.filter fun i => a ∈ F i).card = 4) ∧
      (univ.image F).coveringNum univ = 3 ∧
      (∃ J : Finset (Fin 7), J.card = 3 ∧ (∀ a, ∃ i ∈ J, a ∈ F i) ∧
        ∀ K : Finset (Fin 7), (∀ a, ∃ i ∈ K, a ∈ F i) → J.card ≤ K.card) ∧
      (∀ a, (∑ i, if a ∈ F i then (1 : ℝ)/4 else 0) = 1) ∧
      (∑ _i : Fin 7, (1 : ℝ)/4) = 7/4 ∧
      ∀ x : Fin 7 → ℝ, (∀ i, 0 ≤ x i) →
        (∀ a, 1 ≤ ∑ i, if a ∈ F i then x i else 0) → (7 : ℝ)/4 ≤ ∑ i, x i := by
  let J : Finset (Fin 7) := {0,1,3}
  have ct : J.card = 3 := by decide
  have good : ∀ a, ∃ i ∈ J, a ∈ row i := by
    intro a
    obtain ⟨i, hi, h⟩ := three a
    exact ⟨i, hi, (symmetric i a).mp h⟩
  have low (K : Finset (Fin 7)) (hit : ∀ a, ∃ i ∈ K, a ∈ row i) : 3 ≤ K.card := by
    apply need_three id
    intro a
    obtain ⟨i, hi, h⟩ := hit a
    exact ⟨i, hi, (symmetric a i).mp h⟩
  refine ⟨row, distinct, Seven.size, ?_, ?_, ⟨J, ct, good, fun K h => ct.trans_le (low K h)⟩,
    ?_, ?_, ?_⟩
  · intro a
    rw [through, Seven.size]
  · have covered : ∀ a ∈ (univ : Finset (Fin 7)), ∃ i ∈ univ, a ∈ row i := by
      intro a _
      obtain ⟨i, _, h⟩ := good a
      exact ⟨i, mem_univ _, h⟩
    obtain ⟨K, _, card, hit⟩ := choose_ids covered
    have upper := id_bound (I := univ) (J := J) (F := row) (V := univ)
      (subset_univ J) (fun a _ => good a)
    exact le_antisymm (upper.trans_eq ct)
      ((low K (fun a => hit a (mem_univ a))).trans_eq card)
  · intro a
    rw [← sum_filter, through, sum_const, Seven.size, nsmul_eq_mul]
    norm_num
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · intro x nn load
    have small : ∀ i ∈ (univ : Finset (Fin 7)), (row i ∩ univ).card ≤ 4 := by
      intro i _
      rw [inter_univ, Seven.size]
    have bill := count_mass (x := x) (fun i _ => nn i) (fun a _ => load a) small
    rw [card_univ, Fintype.card_fin] at bill
    norm_num only [Nat.cast_ofNat] at bill
    linarith only [bill]

end CriticalJoin.Uniform
