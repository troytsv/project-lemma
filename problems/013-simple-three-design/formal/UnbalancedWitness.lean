import UnbalancedPhysical
import UnbalancedChecks
import UnbalancedScanEarly
import UnbalancedScanMiddle
import UnbalancedScanLate
import Mathlib.Algebra.BigOperators.Field

namespace Design16.Unbalanced

open Finset
open scoped BigOperators

private theorem row_properties {r : Row} (hr : r ∈ rows) :
    r.1 < 65536 ∧ (decode r.1).card = 7 ∧
    (0 < r.2 ∧ r.2 ≤ denominator) ∧ (15 ∈ decode r.1 → r.2 = denominator) := by
  have h := List.all_eq_true.mp all_rows r hr
  unfold rowOK at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h, onlyMarked⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, bounds⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨mask, size⟩
  refine ⟨of_decide_eq_true mask, ?_, of_decide_eq_true bounds, ?_⟩
  · have hc : (decode r.1).card = (List.finRange 16).countP (fun i => r.1.testBit i.val) := by
      simp only [decode, List.countP_eq_length_filter]
      rfl
    exact hc.trans (eq_of_beq size)
  · intro member
    exact of_decide_eq_true onlyMarked ((mem_decode _ _).1 member)

private theorem keys_nodup : (rows.map Prod.fst).Nodup :=
  (List.isChain_iff_pairwise.mp sorted_masks).imp (fun lt => Nat.ne_of_lt lt)

private theorem rows_nodup : rows.Nodup := List.Nodup.of_map Prod.fst keys_nodup

private theorem row_inj : Set.InjOn (fun r : Row => decode r.1) ↑rows.toFinset := by
  intro r hr s hs e
  have hr' := List.mem_toFinset.mp hr
  have hs' := List.mem_toFinset.mp hs
  exact List.inj_on_of_nodup_map keys_nodup hr' hs'
    (decode_injOn (row_properties hr').1 (row_properties hs').1 e)

private theorem weight_bounds : ∀ B ∈ family, B.card = 7 ∧ 0 < weight B ∧ weight B ≤ 1 := by
  intro B hB
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hB
  obtain ⟨_, hB, ⟨hlo, hhi⟩, _⟩ := row_properties (List.mem_toFinset.mp hr)
  have hd : (0 : ℚ) < denominator := by decide
  unfold weight
  rw [numerator_hit row_inj hr]
  exact ⟨hB, div_pos (by exact_mod_cast hlo) hd, (div_le_one hd).mpr (by exact_mod_cast hhi)⟩

private theorem checked_all (a : Fin 16) : checkFrom a = true := by
  have h : (List.finRange 16).all checkFrom = true := by
    rw [show List.finRange 16 = [0, 1, 2] ++ [3, 4, 5, 6] ++ [7, 8, 9, 10, 11, 12, 13, 14, 15]
      from by decide, List.all_append, List.all_append, scan_early, scan_middle, scan_late]
    rfl
  exact List.all_eq_true.mp h a (List.mem_finRange a)

private theorem triple_weights (T : Block) (hT : T.card = 3) :
    ∑ B ∈ family.filter (fun B => T ⊆ B), weight B = 5 := by
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := triple_in_order hT
  have sumN := (sum_through row_inj rows_nodup a b c).trans
    (checked_triple (checked_all a) hab hbc)
  have sumQ : (↑(∑ B ∈ family.filter (fun B => ({a, b, c} : Block) ⊆ B), numerator B) : ℚ) =
      5 * (denominator : ℚ) := by
    exact_mod_cast sumN
  unfold weight
  rw [← Finset.sum_div, ← Nat.cast_sum, sumQ]
  exact mul_div_cancel_right₀ _ (by decide)

private theorem image_through (rs : List Row) (x : Fin 16) :
    (rs.toFinset.image (fun r => decode r.1)).filter (fun B => x ∈ B) =
      (through x rs).toFinset.image (fun r => decode r.1) := by
  ext B
  simp only [through, mem_filter, mem_image, List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨⟨r, hr, equal⟩, h⟩
    subst B
    exact ⟨r, ⟨hr, (mem_decode _ _).1 h⟩, rfl⟩
  · rintro ⟨r, ⟨hr, h⟩, equal⟩
    subst B
    exact ⟨⟨r, hr, rfl⟩, (mem_decode _ _).2 h⟩

private theorem card_of_rows (picked : List Row) (hn : picked.Nodup) (sub : picked ⊆ rows) :
    (picked.toFinset.image (fun r => decode r.1)).card = picked.length := by
  have hsub : picked.toFinset ⊆ rows.toFinset := by
    intro r hr
    exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hr))
  rw [card_image_of_injOn (fun a ha b hb e => row_inj (hsub ha) (hsub hb) e),
    List.toFinset_card_of_nodup hn]

private theorem through_subset (x : Fin 16) (rs : List Row) : through x rs ⊆ rs :=
  fun _ h => (List.mem_filter.mp h).1

private theorem marked_unit (B : Block) (hB : B ∈ family.filter (fun B => (15 : Fin 16) ∈ B)) :
    weight B = 1 := by
  obtain ⟨hB, mark⟩ := mem_filter.mp hB
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hB
  unfold weight
  rw [numerator_hit row_inj hr, (row_properties (List.mem_toFinset.mp hr)).2.2.2 mark]
  exact div_self (by decide)

/-- A capped rational weighted three-design can have an unbalanced integral point-star. -/
theorem physical_unbalanced_witness :
    ∃ (blocks : Finset (Finset (Fin 16))) (w : Finset (Fin 16) → ℚ),
      (∀ B ∈ blocks, B.card = 7 ∧ 0 < w B ∧ w B ≤ 1) ∧
      (∀ T : Finset (Fin 16), T.card = 3 →
        ∑ B ∈ blocks.filter (fun B => T ⊆ B), w B = 5) ∧
      let marked := blocks.filter (fun B => (15 : Fin 16) ∈ B)
      marked.card = 35 ∧ (∀ B ∈ marked, w B = 1) ∧
        ∃ T : Finset (Fin 16), T.card = 3 ∧ (15 : Fin 16) ∉ T ∧
          3 ≤ (marked.filter (fun B => T ⊆ B)).card := by
  refine ⟨family, weight, weight_bounds, triple_weights, ?_, marked_unit, ?_⟩
  · unfold family
    rw [image_through, card_of_rows (through 15 rows) (rows_nodup.filter _) (through_subset _ _),
      mark_count]
  · refine ⟨{0, 2, 8}, by decide, by decide, ?_⟩
    have filters {B : Block} : ({0, 2, 8} : Block) ⊆ B ↔
        (0 : Fin 16) ∈ B ∧ (2 : Fin 16) ∈ B ∧ (8 : Fin 16) ∈ B := by
      simp [insert_subset_iff]
    simp only [filters]
    rw [← Finset.filter_filter, ← Finset.filter_filter]
    unfold family
    rw [image_through, image_through, image_through, image_through]
    have hn : (through 8 (through 2 (through 0 (through 15 rows)))).Nodup :=
      (((rows_nodup.filter _).filter _).filter _).filter _
    have hsub : through 8 (through 2 (through 0 (through 15 rows))) ⊆ rows := by
      intro r hr
      exact through_subset 15 _ (through_subset 0 _ (through_subset 2 _ (through_subset 8 _ hr)))
    rw [card_of_rows _ hn hsub, ordinary_count]

end Design16.Unbalanced
