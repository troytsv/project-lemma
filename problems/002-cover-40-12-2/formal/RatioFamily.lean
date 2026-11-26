import CoveringNumber
import Family
import Witness

/-! Exact pair covering numbers at the ratio 10:3, and the dependence of the
two outstanding exact cases on the unrestricted fifteen-block exclusion. -/

namespace CoverForty

open Finset

/-- At this ratio, the verified fourteen-block bound of Problem 001 excludes
every covering with fewer than fifteen blocks. -/
theorem ratio_lower {n b : ℕ} (hn : 0 < n) (h : Feasible (10 * n) (3 * n) b) :
    15 ≤ b := by
  obtain ⟨B, hsize, hcover⟩ := h
  exact L14.covering_card_lower_bound (by omega) (by omega) B hsize hcover

theorem ratio_fifteen_exact {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) :
    coveringNumber (10 * n) (3 * n) = 15 := by
  apply coveringNumber_eq_of_bounds (by omega)
  · exact (feasible_iff_exact (by omega)).mpr (Family.fifteen_block_upper n hn)
  · exact fun _ => ratio_lower (by omega)

theorem ratio_three_exact : coveringNumber 30 9 = 15 :=
  ratio_fifteen_exact (n := 3) (Or.inl rfl)

theorem ratio_at_least_five_exact {n : ℕ} (hn : 5 ≤ n) :
    coveringNumber (10 * n) (3 * n) = 15 :=
  ratio_fifteen_exact (Or.inr hn)

private def maskBlock (v : ℕ) (mask : ℕ) : Finset (Fin v) :=
  univ.filter fun p => mask.testBit p.val = true

-- The twelve affine lines on nine points, followed by five triples through point nine.
private def tenBlock (i : Fin 17) : Finset (Fin 10) :=
  maskBlock 10 (#[73, 146, 292, 273, 98, 140, 161, 266, 84, 7, 56, 448, 515, 524, 560, 704, 769] : Array ℕ)[i.val]!

private theorem ten_witness : 17 ∈ L14.coveringBlockCounts 10 3 := by
  refine ⟨tenBlock, by decide, ?_⟩
  change ∀ x y : Fin 10, x ≠ y → ∃ i, x ∈ tenBlock i ∧ y ∈ tenBlock i
  decide

/-- Count the partners of each point and then count all incidences. A block through
a given point supplies at most two of its nine partners. -/
theorem ten_lower {b : ℕ} (h : Feasible 10 3 b) : 17 ≤ b := by
  obtain ⟨B, hsize, hcover⟩ := h
  let through (x : Fin 10) := univ.filter (fun i => x ∈ B i)
  have degree (x : Fin 10) : 5 ≤ (through x).card := by
    have partners : univ.erase x ⊆ (through x).biUnion (fun i => (B i).erase x) := by
      intro y hy
      have hyx := (mem_erase.mp hy).1
      obtain ⟨i, hx, hy'⟩ := hcover x y hyx.symm
      exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hx⟩, mem_erase.mpr ⟨hyx, hy'⟩⟩
    have bound : 9 ≤ (through x).card * 2 := calc
      _ = (univ.erase x).card := by simp [card_erase_of_mem (mem_univ x)]
      _ ≤ ((through x).biUnion (fun i => (B i).erase x)).card := card_le_card partners
      _ ≤ ∑ i ∈ through x, ((B i).erase x).card := card_biUnion_le
      _ ≤ ∑ _i ∈ through x, 2 := by
        apply sum_le_sum
        intro i hi
        rw [card_erase_of_mem (mem_filter.mp hi).2]
        have := hsize i
        omega
      _ = _ := by simp
    omega
  have bound : 50 ≤ b * 3 := calc
    _ = ∑ _x : Fin 10, 5 := by decide
    _ ≤ ∑ x : Fin 10, (through x).card := sum_le_sum fun x _ => degree x
    _ = ∑ i : Fin b, (B i).card := by
      simp only [through, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      simp [sum_ite_mem]
    _ ≤ ∑ _i : Fin b, 3 := sum_le_sum fun i _ => hsize i
    _ = _ := by simp
  omega

theorem ratio_one_exact : coveringNumber 10 3 = 17 :=
  coveringNumber_eq_of_bounds (by decide) ((feasible_iff_exact (by decide)).mpr ten_witness)
    (fun _ => ten_lower)

-- La Jolla Covering Repository, (20,6,2), simulated-annealing construction
-- transcribed in family/verify.py. The historical optimality attribution is in family/README.md.
private def twentyBlock (i : Fin 16) : Finset (Fin 20) :=
  maskBlock 20 (#[4281, 34104, 36417, 75802, 86912, 140066, 155736, 279559, 323588, 328036, 399492, 537729, 543009, 561346, 754689, 786972] : Array ℕ)[i.val]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem twenty_witness : 16 ∈ L14.coveringBlockCounts 20 6 := by
  refine ⟨twentyBlock, by decide, ?_⟩
  change ∀ x y : Fin 20, x ≠ y → ∃ i, x ∈ twentyBlock i ∧ y ∈ twentyBlock i
  decide

theorem ratio_two_upper : Feasible 20 6 16 :=
  (feasible_iff_exact (by decide)).mpr twenty_witness

theorem ratio_four_upper : Feasible 40 12 16 :=
  (feasible_iff_exact (by decide)).mpr sixteen_block_cover

/-- Replace each point by two distinct copies. This works even if the original
blocks are undersized or repeated and retains the number of block slots. -/
theorem double_twenty_cover {b : ℕ} (h : Feasible 20 6 b) : Feasible 40 12 b := by
  obtain ⟨B, hsize, hcover⟩ := (feasible_iff_exact (by decide)).mp h
  exact (feasible_iff_exact (by decide)).mpr (L14.replicate_cover (by decide) B hsize hcover 2)

theorem ratio_four_bounds : 15 ≤ coveringNumber 40 12 ∧ coveringNumber 40 12 ≤ 16 := by
  have h := Nat.sInf_mem ⟨16, (feasible_iff_exact (by decide)).mp ratio_four_upper⟩
  exact ⟨ratio_lower (n := 4) (by decide) ((feasible_iff_exact (by decide)).mpr h),
    coveringNumber_le (by decide) ratio_four_upper⟩

theorem ratio_two_bounds : 15 ≤ coveringNumber 20 6 ∧ coveringNumber 20 6 ≤ 16 := by
  have h := Nat.sInf_mem ⟨16, twenty_witness⟩
  exact ⟨ratio_lower (n := 2) (by decide) ((feasible_iff_exact (by decide)).mpr h),
    coveringNumber_le (by decide) ratio_two_upper⟩

/-- Exactness at forty points is equivalent to the sole missing exclusion. -/
theorem ratio_four_exact_iff : coveringNumber 40 12 = 16 ↔ ¬ Feasible 40 12 15 := by
  constructor
  · intro h h₁₅
    have hle := coveringNumber_le (by decide) h₁₅
    omega
  · intro h
    apply coveringNumber_eq_of_bounds (by decide) ratio_four_upper
    intro b hb
    have hlow := ratio_lower (n := 4) (by decide) hb
    by_contra! hlt
    have heq : b = 15 := by omega
    exact h (heq ▸ hb)

theorem ratio_two_exact_of_no_fifteen (h : ¬ Feasible 40 12 15) :
    coveringNumber 20 6 = 16 := by
  apply coveringNumber_eq_of_bounds (by decide) ratio_two_upper
  intro b hb
  have hlow := ratio_lower (n := 2) (by decide) hb
  by_contra! hlt
  have heq : b = 15 := by omega
  exact h (double_twenty_cover (heq ▸ hb))

/-- All claimed values follow from the exclusion at scale four. -/
theorem ratio_classification_of_no_fifteen (h : ¬ Feasible 40 12 15)
    {n : ℕ} (hn : 0 < n) :
    coveringNumber (10 * n) (3 * n) =
      if n = 1 then 17 else if n = 2 ∨ n = 4 then 16 else 15 := by
  by_cases h1 : n = 1
  · subst n
    simpa using ratio_one_exact
  by_cases h2 : n = 2 ∨ n = 4
  · rcases h2 with rfl | rfl
    · simpa using ratio_two_exact_of_no_fifteen h
    · simpa using ratio_four_exact_iff.mpr h
  simpa [h1, h2] using ratio_fifteen_exact (n := n) (by omega)

/-- The full family statement and the unrestricted fifteen-block exclusion
are equivalent, since the family includes the scale-four case. -/
theorem ratio_classification_iff :
    (∀ n : ℕ, 0 < n →
      coveringNumber (10 * n) (3 * n) =
        if n = 1 then 17 else if n = 2 ∨ n = 4 then 16 else 15) ↔
      ¬ Feasible 40 12 15 := by
  constructor
  · intro h
    apply ratio_four_exact_iff.mp
    simpa using h 4 (by decide)
  · intro h n hn
    exact ratio_classification_of_no_fifteen h hn

#print axioms coveringNumber_isLeast_distinct
#print axioms ratio_lower
#print axioms ratio_one_exact
#print axioms ratio_two_upper
#print axioms ratio_three_exact
#print axioms ratio_at_least_five_exact
#print axioms ratio_four_upper
#print axioms double_twenty_cover
#print axioms ratio_four_exact_iff
#print axioms ratio_two_exact_of_no_fifteen
#print axioms ratio_classification_of_no_fifteen
#print axioms ratio_classification_iff

end CoverForty
