import CCSide
import GCLoads
import GCStep

namespace CriticalJoin.Greedy
open Finset RealPrice Restrict
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U : Finset α} {x : ι → ℝ} {i : ι}

/-- Keep exactly the active original IDs. Each surviving label has its
entire original set of incident IDs, even for coincident columns. -/
theorem residual (hx : ExactLoad I F W x) (hv : ∀ j ∈ I, Valid (orig F W j) (x j))
    (hw : U ⊆ W) (small : ∀ j ∈ active I F U, (F j ∩ U).card ≤ 3) :
    Traces I F W x U := by
  have same (a : α) (ha : a ∈ U) :
      (active I F U).filter (fun i => a ∈ F i) = I.filter (fun i => a ∈ F i) := loads ha
  have full : ExactLoad (active I F U) F U x := by
    intro a ha
    rw [← sum_filter, same a ha, sum_filter]
    exact hx a (hw ha)
  have cv : Covered (active I F U) F U := by
    intro a ha
    by_contra none
    have zero : (∑ i ∈ active I F U, if a ∈ F i then x i else 0) = 0 :=
      sum_eq_zero fun i hi => ite_eq_right fun h => none ⟨i, hi, h⟩
    exact one_ne_zero ((full a ha).symm.trans zero)
  refine ⟨hw, filter_subset _ _, same, full, cv, ?_⟩
  intro j hj
  obtain ⟨hjI, positive⟩ := mem_filter.mp hj
  exact ⟨hv j hjI, card_pos.mpr positive, card_le_card (inter_subset_inter_left hw), small j hj⟩

/-- Every selected ID really removes its labels, and the residual cover
number is that of the actual surviving IDs. -/
theorem restore {T : Finset ι} (ts : T ⊆ I) (eq : U = W \ T.biUnion F)
    (cv : Covered (active I F U) F U) :
    Disjoint T (active I F U) ∧ rank I F W ≤ T.card + rank (active I F U) F U := by
  classical
  constructor
  · refine disjoint_left.mpr fun j hj h => ?_
    obtain ⟨_, a, ha, hf⟩ := mem_active.mp h
    rw [eq] at ha
    exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨j, hj, hf⟩)
  obtain ⟨J, sub, num, hits⟩ := choose_ids (I := active I F U) (F := F) (V := U) cv
  have ji : J ⊆ I := by
    intro j hj
    exact (mem_filter.mp (mem_filter.mp (sub hj)).1).1
  have cover : ∀ a ∈ W, ∃ j ∈ T ∪ J, a ∈ F j := by
    intro a ha
    by_cases h : a ∈ T.biUnion F
    · obtain ⟨j, hj, hf⟩ := mem_biUnion.mp h
      exact ⟨j, mem_union.mpr (.inl hj), hf⟩
    have hu : a ∈ U := eq.symm ▸ mem_sdiff.mpr ⟨ha, h⟩
    obtain ⟨j, hj, hf⟩ := hits a hu
    exact ⟨j, mem_union.mpr (.inr hj), hf⟩
  calc
    rank I F W ≤ (T ∪ J).card := id_bound (union_subset ts ji) cover
    _ ≤ T.card + J.card := card_union_le _ _
    _ = _ := congrArg (T.card + ·) num

/-- Induct on the actual set of live labels, with no abstract ranking oracle. -/
theorem descend (law : Scalar) (hx : ExactLoad I F W x)
    (hv : ∀ i ∈ I, Valid (orig F W i) (x i)) (hw : U ⊆ W) :
    ∃ T ⊆ I, ∃ V, V = U \ T.biUnion F ∧ Traces I F W x V ∧
      21 * (T.card : ℝ) + 19 * (V.card : ℝ) / 4 + cost (active I F V) (orig F W) x ≤
        balance I F W x U := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases step_or_done law hx hv hw with ⟨hz, small⟩ | ⟨j, hj, step⟩
    · refine ⟨∅, empty_subset _, U, by simp, residual hx hv hw small, ?_⟩
      simp [balance, hz]
    · obtain ⟨jI, a, ha, hf⟩ := mem_active.mp hj
      have proper : U \ F j ⊂ U := ⟨sdiff_subset, fun sup => (mem_sdiff.mp (sup ha)).2 hf⟩
      obtain ⟨S, ss, V, eq, trace, pay⟩ :=
        ih (U \ F j) proper (Subset.trans sdiff_subset hw)
      refine ⟨insert j S, insert_subset jI ss, V, eq.trans ?_, trace, ?_⟩
      · ext b
        simp only [biUnion_insert, mem_sdiff, mem_union, not_or, and_assoc]
      · have hcard : ((insert j S).card : ℝ) ≤ (S.card : ℝ) + 1 := by
          exact_mod_cast card_insert_le j S
        linarith only [pay, step, hcard]

theorem ordered_choice (law : Scalar) (hx : ExactLoad I F W x)
    (hv : ∀ i ∈ I, Valid (orig F W i) (x i)) (hn : I.card ≤ W.card) :
    ∃ T U, Outcome I F W x T U := by
  obtain ⟨T, ts, U, eq, tr, paid⟩ := descend law hx hv (Subset.refl W)
  rw [first_balance hv] at paid
  have cv := tr.2.2.2.2.1
  obtain ⟨dis, cover⟩ := restore ts eq cv
  exact ⟨T, U, ts, eq, dis, tr, cover, paid, initial_bill hx hn⟩

theorem cover_of_trace (law : Scalar) (hx : ExactLoad I F W x)
    (hv : ∀ i ∈ I, Valid (orig F W i) (x i)) (hn : I.card ≤ W.card)
    (trace : TraceInput I F W x) :
    21 * (rank I F W : ℝ) ≤ 20 * mass I x + 4 * (W.card : ℝ) := by
  obtain ⟨T, U, _, _, _, tr, rk, pay, cap⟩ := ordered_choice law hx hv hn
  have he : (rank I F W : ℝ) ≤ (T.card : ℝ) + (rank (active I F U) F U : ℝ) := by
    exact_mod_cast rk
  linarith only [he, trace U tr, pay, cap]

end CriticalJoin.Greedy
