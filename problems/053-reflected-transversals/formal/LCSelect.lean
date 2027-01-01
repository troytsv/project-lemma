import LCRatio

namespace CriticalJoin.Lines
open Finset Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x g : ι → ℝ} {A B : ℝ}

/-- Select positive credits in descending credit per unit of mass. Every
skipped positive ID meets a selected one on W at least as high in that order.
The choices have disjoint traces, regardless of intersections outside W. -/
theorem sorted_choice
    (pos : ∀ i ∈ I, 0 < x i)
    (cap : ∀ a ∈ W, (∑ i ∈ I, if a ∈ F i then x i else 0) ≤ 1)
    (pay : ∀ i ∈ I, ((orig F W i : ℝ) - ((orig F W i : ℝ) - 1) * x i) * g i ≤
      x i * max 0 (A * x i + B * (orig F W i : ℝ) - 1)) :
    ∃ T ⊆ I, (∀ i ∈ T, 0 < g i) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (F i ∩ W) (F j ∩ W)) ∧
      (∀ j ∈ I, 0 < g j → j ∉ T →
        ∃ i ∈ T, g j / x j ≤ g i / x i ∧ ¬ Disjoint (F i ∩ W) (F j ∩ W)) ∧
      (∑ i ∈ I, g i) ≤ ∑ i ∈ T, (A * x i + B * (orig F W i : ℝ) - 1) := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases live : ∃ i ∈ I, 0 < g i
    · obtain ⟨i, hi, gp, top, J, sub, mem, spent⟩ := choose_pivot pos cap pay live
      have ji : J ⊆ I := sub.1
      obtain ⟨T, tj, good, dis, skip, paid⟩ :=
        ih J sub (fun j hj => pos j (ji hj)) (cap_subset pos cap ji)
          (fun j hj => pay j (ji hj))
      have ti : T ⊆ I := Subset.trans tj ji
      have fresh : i ∉ T := fun h => ((mem i hi).mp (tj h)).1 rfl
      have sep (j : ι) (hj : j ∈ T) := ((mem j (ti hj)).mp (tj hj)).2
      refine ⟨insert i T, insert_subset hi ti, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | h
        · exact gp
        · exact good j h
      · intro j hj k hk ne
        rcases mem_insert.mp hj with rfl | h
        · exact sep k (mem_of_mem_insert_of_ne hk ne.symm)
        rcases mem_insert.mp hk with rfl | h'
        · exact (sep j h).symm
        · exact dis j h k h' ne
      · intro j hj gj missing
        have ne : j ≠ i := fun h => missing (mem_insert.mpr (Or.inl h))
        by_cases jJ : j ∈ J
        · obtain ⟨k, kt, cmp, clash⟩ :=
            skip j jJ gj (fun h => missing (mem_insert_of_mem h))
          exact ⟨k, mem_insert_of_mem kt, cmp, clash⟩
        · exact ⟨i, mem_insert_self _ _, top j hj, fun apart =>
            jJ ((mem j hj).mpr ⟨ne, apart⟩)⟩
      · rw [sum_insert fresh]
        exact spent.trans (add_le_add le_rfl paid)
    · refine ⟨∅, empty_subset _, ?_, ?_, ?_, ?_⟩
      · intro i hi
        exact (notMem_empty i hi).elim
      · intro i hi
        exact (notMem_empty i hi).elim
      · intro j hj gj
        exact (live ⟨j, hj, gj⟩).elim
      · rw [sum_empty]
        exact sum_nonpos fun j hj => le_of_not_gt fun p => live ⟨j, hj, p⟩

end CriticalJoin.Lines
