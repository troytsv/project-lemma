import ESExact
import GCVerified

/-!
On an exact fractional cover, restart with a sparse support at each smaller
target. A paid ID covers its entire intersection with the current target.
The remaining estimate on traces is a hypothesis of the final theorem.
-/
namespace CriticalJoin.Greedy
open Finset RealPrice Restrict
set_option autoImplicit false
universe u v

section
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I J : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}

private theorem covered21 (hx : ExactLoad I F W x) : Covered I F W := by
  intro a ha
  by_contra miss
  have zero : (∑ i ∈ I, if a ∈ F i then x i else 0) = 0 :=
    sum_eq_zero fun i hi => ite_eq_right fun h => miss ⟨i, hi, h⟩
  exact one_ne_zero ((hx a ha).symm.trans zero)

/-- An exact cover on fewer IDs still supplies a cover on the original IDs. -/
theorem rank_lift21 (sub : J ⊆ I) (hx : ExactLoad J F W x) :
    rank I F W ≤ rank J F W := by
  obtain ⟨T, ht, ct, hits⟩ := choose_ids (I := J) (F := F) (V := W) (covered21 hx)
  have ti : T ⊆ I := Subset.trans (Subset.trans ht (filter_subset _ _)) sub
  exact (id_bound ti hits).trans_eq ct

/-- Choosing a single ID at or above the threshold. Only this ID is
removed from the pool, even if several columns have the same trace. -/
theorem pay_one21 [DecidableEq ι] {i : ι} (hx : ExactLoad I F W x) (hi : i ∈ I)
    (pay : 21 ≤ 20 * x i + 4 * (orig F W i : ℝ)) :
    ExactLoad (I.erase i) F (W \ F i) x ∧
    rank I F W ≤ rank (I.erase i) F (W \ F i) + 1 ∧
    20 * mass (I.erase i) x + 4 * ((W \ F i).card : ℝ) + 21 ≤
      20 * mass I x + 4 * (W.card : ℝ) := by
  have rest : ExactLoad (I.erase i) F (W \ F i) x := by
    intro a ha
    obtain ⟨hw, miss⟩ := mem_sdiff.mp ha
    have e := hx a hw
    rw [← sum_erase_add I (fun j => if a ∈ F j then x j else 0) hi,
        ite_eq_right miss, add_zero] at e
    exact e
  refine ⟨rest, ?_, ?_⟩
  · obtain ⟨T, ht, ct, hits⟩ :=
      choose_ids (I := I.erase i) (F := F) (V := W \ F i) (covered21 rest)
    have ti : T ⊆ I := fun _ h => (mem_erase.mp (mem_filter.mp (ht h)).1).2
    have cv : ∀ a ∈ W, ∃ j ∈ insert i T, a ∈ F j := by
      intro a ha
      by_cases h : a ∈ F i
      · exact ⟨i, mem_insert_self _ _, h⟩
      obtain ⟨j, hj, hf⟩ := hits a (mem_sdiff.mpr ⟨ha, h⟩)
      exact ⟨j, mem_insert_of_mem hj, hf⟩
    calc
      rank I F W ≤ (insert i T).card := id_bound (insert_subset hi ti) cv
      _ ≤ T.card + 1 := card_insert_le _ _
      _ = _ := congrArg (· + 1) ct
  · have remove : mass (I.erase i) x + x i = mass I x := sum_erase_add I x hi
    have split : ((W \ F i).card : ℝ) + (orig F W i : ℝ) = (W.card : ℝ) := by
      change ((W \ F i).card : ℝ) + ((F i ∩ W).card : ℝ) = _
      rw [inter_comm]
      exact_mod_cast card_sdiff_add_card_inter W (F i)
    linarith only [pay, remove, split]

end

/-- The additive rank bound for arbitrary nonnegative exact loads,
conditional only on the residual trace inequality at these two types. -/
theorem exact21 {α : Type u} {ι : Type v} [DecidableEq α]
    (trace : ∀ (J : Finset ι) (G : ι → Finset α) (U : Finset α) (y : ι → ℝ),
      TraceInput J G U y)
    {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}
    (nn : ∀ i ∈ I, 0 ≤ x i) (hx : ExactLoad I F W x) :
    21 * (rank I F W : ℝ) ≤ 20 * mass I x + 4 * (W.card : ℝ) := by
  classical
  induction W using Finset.strongInductionOn generalizing I x with
  | _ W ih =>
    by_cases empty : W = ∅
    · subst W
      have zero : rank I F ∅ ≤ (∅ : Finset ι).card :=
        id_bound (empty_subset I) (fun a ha => (notMem_empty a ha).elim)
      have r : rank I F ∅ = 0 := le_antisymm zero (Nat.zero_le _)
      have nonneg : 0 ≤ mass I x := sum_nonneg nn
      rw [r, card_empty, Nat.cast_zero]
      linarith only [nonneg]
    obtain ⟨J, y, sub, _, pos, live, _, size, unit, _, _, cheap, _⟩ :=
      sparse_exact nn hx
    have lift : (rank I F W : ℝ) ≤ (rank J F W : ℝ) := by
      exact_mod_cast rank_lift21 sub unit
    suffices bound : 21 * (rank J F W : ℝ) ≤ 20 * mass J y + 4 * (W.card : ℝ) by
      linarith only [lift, bound, cheap]
    by_cases paid : ∃ i ∈ J, 21 ≤ 20 * y i + 4 * (orig F W i : ℝ)
    · obtain ⟨i, hi, pay⟩ := paid
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (F i ∩ W).card from live i hi)
      obtain ⟨hf, hw⟩ := mem_inter.mp ha
      have smaller : W \ F i ⊂ W := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hw)).2 hf⟩
      obtain ⟨rest, rankStep, budget⟩ := pay_one21 unit hi pay
      have nonneg : ∀ j ∈ J.erase i, 0 ≤ y j :=
        fun j hj => (pos j (mem_erase.mp hj).2).le
      have induced := ih (W \ F i) smaller nonneg rest
      have step : (rank J F W : ℝ) ≤ (rank (J.erase i) F (W \ F i) : ℝ) + 1 := by
        exact_mod_cast rankStep
      linarith only [induced, step, budget]
    · have valid : ∀ i ∈ J, Valid (orig F W i) (y i) := by
        intro i hi
        have strict : 20 * y i + 4 * (orig F W i : ℝ) < 21 :=
          lt_of_not_ge fun h => paid ⟨i, hi, h⟩
        refine ⟨live i hi, ?_, pos i hi, strict⟩
        by_contra above
        have six : (6 : ℝ) ≤ (orig F W i : ℝ) := by
          exact_mod_cast (show 6 ≤ orig F W i by omega)
        linarith only [pos i hi, strict, six]
      exact finish unit valid size (trace J F W y)

end CriticalJoin.Greedy
