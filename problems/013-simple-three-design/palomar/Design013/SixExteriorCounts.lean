module

public import Design013.FourthOrder

@[expose] public section

open Finset
namespace Design16.FourthOrder

/-- Count the incidences between a family of traces and a set of exterior points. -/
theorem trace_sum (S : Finset Points) (O : Points) :
    (∑ u ∈ O, (S.filter fun B => u ∈ B).card) = ∑ B ∈ S, (B ∩ O).card := by
  simp only [show ∀ B : Points, B ∩ O = O.filter (· ∈ B) by
    intro B
    ext u
    simp [and_comm]]
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- In a constant trace layer, each block contributes the same number of incidences. -/
theorem trace_sum_of_card (S : Finset Points) (O : Points) (n : ℕ)
    (h : ∀ B ∈ S, (B ∩ O).card = n) :
    (∑ u ∈ O, (S.filter fun B => u ∈ B).card) = S.card * n := by
  rw [trace_sum, sum_congr rfl h]
  simp

/-- Two blocks with common part K and one endpoint each exclude exactly
the core and both endpoints from their exterior. -/
theorem exterior_sdiff_union (K : Points) (x y : Fin 16) :
    (univ : Points) \ (insert x K ∪ insert y K) = univ \ insert x (insert y K) := by
  ext u
  simp only [mem_sdiff, mem_union, mem_insert, mem_univ, true_and]
  tauto

theorem exterior_card (K : Points) (x y : Fin 16)
    (hK : K.card = 6) (hx : x ∉ K) (hy : y ∉ K) (hxy : x ≠ y) :
    ((univ : Points) \ insert x (insert y K)).card = 8 := by
  have hxi : x ∉ insert y K := by simp [hxy, hx]
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_insert_of_notMem hxi, card_insert_of_notMem hy, hK]

/-- Split a block into the common core, the two endpoints and the exterior. -/
theorem exterior_trace_add (B K : Points) (x y : Fin 16)
    (hx : x ∉ K) (hy : y ∉ K) (hxy : x ≠ y) :
    (B ∩ ((univ : Points) \ insert x (insert y K))).card + (B ∩ K).card +
      (if x ∈ B then 1 else 0) + (if y ∈ B then 1 else 0) = B.card := by
  have hs : B ∩ ((univ : Points) \ insert x (insert y K)) =
      B \ insert x (insert y K) := by
    ext u
    simp
  rw [hs]
  have hsum := card_sdiff_add_card_inter B (insert x (insert y K))
  have inner (p : Fin 16) (D : Points) (hp : p ∉ D) :
      (B ∩ insert p D).card = (B ∩ D).card + if p ∈ B then 1 else 0 := by
    by_cases h : p ∈ B
    · rw [inter_insert_of_mem h, card_insert_of_notMem (fun hm => hp (mem_inter.mp hm).2)]
      simp [h]
    · rw [inter_insert_of_notMem h]
      simp [h]
  have hxi : x ∉ insert y K := by simp [hxy, hx]
  rw [inner x _ hxi, inner y K hy] at hsum
  omega

end Design16.FourthOrder
