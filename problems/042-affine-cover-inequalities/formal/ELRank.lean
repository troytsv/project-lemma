import ELFamily

namespace CriticalJoin.Greedy
open Finset RealPrice Restrict Lift
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {J : Finset (ID ι)}
  {G : ID ι → Finset α} {W : Finset α} {y : ID ι → ℝ}

omit [DecidableEq α] in
/-- Project any chosen copies to their actual parents, on any target they hit.
Two different descendants of a parent cost at most one original choice. -/
theorem transfer_choices (link : ∀ z ∈ J, z.1 ∈ I ∧ G z ⊆ F z.1)
    {T : Finset (ID ι)} (sub : T ⊆ J) (cov : Covered T G W) :
    ∃ K ⊆ I, K.card ≤ T.card ∧ Covered K F W ∧
      ∀ i, i ∈ K ↔ ∃ z ∈ T, z.1 = i := by
  classical
  refine ⟨T.image Prod.fst, ?_, card_image_le, ?_, fun _ => mem_image⟩
  · intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    exact (link z (sub hz)).1
  · intro b hb
    obtain ⟨z, hz, hit⟩ := cov b hb
    exact ⟨z.1, mem_image_of_mem Prod.fst hz, (link z (sub hz)).2 hit⟩

/-- The covering number is compared only after proving coverability. -/
theorem transfer_rank (link : ∀ z ∈ J, z.1 ∈ I ∧ G z ⊆ F z.1)
    (ex : ExactLoad J G W y) : rank I F W ≤ rank J G W := by
  have cov : Covered J G W := by
    intro a ha
    by_contra miss
    have hz : (∑ z ∈ J, if a ∈ G z then y z else 0) = 0 := by
      apply sum_eq_zero
      intro z hz
      exact ite_eq_right (fun h => miss ⟨z, hz, h⟩)
    exact one_ne_zero ((ex a ha).symm.trans hz)
  obtain ⟨T, sub, sz, meet⟩ := choose_ids cov
  have tj : T ⊆ J := Subset.trans sub (filter_subset _ _)
  obtain ⟨K, ki, small, hit, _⟩ := transfer_choices link tj meet
  exact (id_bound ki hit).trans (small.trans sz.le)

theorem trim_family (hy : ∀ z ∈ J, 0 ≤ y z) (ex : ExactLoad J G W y) :
    ∃ P ⊆ J, (∀ z ∈ P, 0 < y z ∧ 0 < orig G W z) ∧ ExactLoad P G W y ∧
      mass P y ≤ mass J y := by
  classical
  let P := J.filter fun z => 0 < y z ∧ 0 < orig G W z
  have sub : P ⊆ J := filter_subset _ _
  refine ⟨P, sub, fun _ hz => (mem_filter.mp hz).2, ?_, ?_⟩
  · intro a ha
    rw [← ex a ha]
    refine sum_subset sub ?_
    intro z hz missing
    by_cases hit : a ∈ G z
    · have live : 0 < orig G W z := card_pos.mpr ⟨a, mem_inter.mpr ⟨hit, ha⟩⟩
      have h : ¬ 0 < y z := fun h => missing (mem_filter.mpr ⟨hz, h, live⟩)
      exact (ite_eq_left hit).trans (le_antisymm (le_of_not_gt h) (hy z hz))
    · exact ite_eq_right hit
  · exact sum_le_sum_of_subset_of_nonneg sub fun z hz _ => hy z hz

end CriticalJoin.Greedy
