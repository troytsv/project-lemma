import GCDefs

namespace CriticalJoin.Lines
open Finset RealPrice Greedy Restrict
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I T : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}

/-- Remove only the chosen IDs from the original pool. An ID skipped for an
intersection can still be needed to obtain unit load outside the chosen sets. -/
theorem exterior (hx : ExactLoad I F W x) (sub : T ⊆ I) :
    ∃ (J : Finset ι) (U : Finset α),
      (∀ j, j ∈ J ↔ j ∈ I ∧ j ∉ T) ∧ U = W \ T.biUnion F ∧
      ExactLoad J F U x ∧ mass J x + mass T x = mass I x ∧
      rank I F W ≤ T.card + rank J F U := by
  classical
  let J := I \ T
  let U := W \ T.biUnion F
  have ji : J ⊆ I := sdiff_subset
  have rem : ExactLoad J F U x := by
    intro a ha
    obtain ⟨aw, no⟩ := mem_sdiff.mp ha
    rw [← hx a aw]
    apply sum_subset ji
    intro j hj absent
    apply ite_eq_right
    intro hit
    have jt : j ∈ T := by
      by_contra miss
      exact absent (mem_sdiff.mpr ⟨hj, miss⟩)
    exact no (mem_biUnion.mpr ⟨j, jt, hit⟩)
  have cov : Covered J F U := by
    intro a ha
    by_contra miss
    have zero : (∑ j ∈ J, if a ∈ F j then x j else 0) = 0 :=
      sum_eq_zero fun j hj => ite_eq_right fun hit => miss ⟨j, hj, hit⟩
    exact one_ne_zero ((rem a ha).symm.trans zero)
  refine ⟨J, U, fun _ => mem_sdiff, rfl, rem, sum_sdiff sub, ?_⟩
  obtain ⟨K, kp, card, hits⟩ := choose_ids (I := J) (F := F) (V := U) cov
  have ki : K ⊆ I := Subset.trans (Subset.trans kp (filter_subset _ _)) ji
  have full : Covered (T ∪ K) F W := by
    intro a ha
    by_cases h : a ∈ T.biUnion F
    · obtain ⟨j, hj, hit⟩ := mem_biUnion.mp h
      exact ⟨j, mem_union.mpr (.inl hj), hit⟩
    · obtain ⟨j, hj, hit⟩ := hits a (mem_sdiff.mpr ⟨ha, h⟩)
      exact ⟨j, mem_union.mpr (.inr hj), hit⟩
  calc
    rank I F W ≤ (T ∪ K).card := id_bound (union_subset sub ki) full
    _ ≤ T.card + K.card := card_union_le _ _
    _ = _ := congrArg (T.card + ·) card

end CriticalJoin.Lines
