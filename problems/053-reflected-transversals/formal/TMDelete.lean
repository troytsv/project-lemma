import TMSide
import PriceScalar

namespace CriticalJoin.Terminal
open Finset RealPrice Restrict Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U V S : Finset α} {x : ι → ℝ}

/-- Exactly those active IDs whose entire trace is lost are charged.
No restriction on how many different IDs have the same trace. -/
theorem cost_delete (I : Finset ι) (F : ι → Finset α) (W : Finset α)
    (x : ι → ℝ) (U S : Finset α) :
    cost (active I F U) (orig F W) x =
      lost I F W x U S + cost (active I F (U \ S)) (orig F W) x := by
  have rem : (active I F U).filter (fun i => ¬ F i ∩ U ⊆ S) = active I F (U \ S) := by
    ext i
    rw [mem_filter]
    constructor
    · rintro ⟨hi, keep⟩
      by_contra gone
      apply keep
      intro a ha
      obtain ⟨hf, hu⟩ := mem_inter.mp ha
      by_contra ns
      exact gone (mem_active.mpr ⟨(mem_active.mp hi).1, a, mem_sdiff.mpr ⟨hu, ns⟩, hf⟩)
    · intro hi
      refine ⟨active_mono sdiff_subset hi, ?_⟩
      obtain ⟨_, a, ha, hf⟩ := mem_active.mp hi
      obtain ⟨hu, ns⟩ := mem_sdiff.mp ha
      exact fun sub => ns (sub (mem_inter.mpr ⟨hf, hu⟩))
  rw [← rem]
  exact (sum_filter_add_sum_filter_not (active I F U) (fun i => F i ∩ U ⊆ S)
    (fun i => C (orig F W i) (x i))).symm

theorem cost_id_gt_two (tr : Traces I F W x U) {i : ι} (hi : i ∈ dead I F U S) :
    2 < C (orig F W i) (x i) :=
  (RealPrice.basic (tr.2.2.2.2.2 i (mem_filter.mp hi).1).1).1

theorem lost_nonneg (tr : Traces I F W x U) (S : Finset α) :
    0 ≤ lost I F W x U S := by
  unfold lost RealPrice.cost
  exact sum_nonneg fun i hi => le_trans (by norm_num : (0 : ℝ) ≤ 2) (cost_id_gt_two tr hi).le

theorem lost_gt_two (tr : Traces I F W x U) {i : ι} (hi : i ∈ dead I F U S) :
    2 < lost I F W x U S := by
  unfold lost RealPrice.cost
  apply lt_of_lt_of_le (cost_id_gt_two tr hi)
  exact single_le_sum (f := fun j => C (orig F W j) (x j))
    (fun j hj => le_trans (by norm_num : (0 : ℝ) ≤ 2) (cost_id_gt_two tr hj).le) hi

/-- Restore all the removed labels with a cover of S using the same pool I. -/
theorem restore (cv : Covered I F U) (sub : S ⊆ U) :
    rank I F U ≤ rank I F (U \ S) + rank I F S := by
  classical
  obtain ⟨L, sl, cl, hl⟩ := choose_ids (I := I) (F := F) (V := U \ S) (cv.mono sdiff_subset)
  obtain ⟨R, sr, cr, hr⟩ := choose_ids (I := I) (F := F) (V := S) (cv.mono sub)
  have inI : L ∪ R ⊆ I := union_subset
    (Subset.trans sl (filter_subset _ _)) (Subset.trans sr (filter_subset _ _))
  have hit : ∀ a ∈ U, ∃ i ∈ L ∪ R, a ∈ F i := by
    intro a ha
    by_cases inside : a ∈ S
    · obtain ⟨i, hi, h⟩ := hr a inside
      exact ⟨i, mem_union.mpr (Or.inr hi), h⟩
    · obtain ⟨i, hi, h⟩ := hl a (mem_sdiff.mpr ⟨ha, inside⟩)
      exact ⟨i, mem_union.mpr (Or.inl hi), h⟩
  calc
    rank I F U ≤ (L ∪ R).card := id_bound inI hit
    _ ≤ L.card + R.card := card_union_le _ _
    _ = rank I F (U \ S) + rank I F S := congrArg₂ (· + ·) cl cr

theorem via_one {i : ι} (hi : i ∈ I) (sub : S ⊆ F i) : rank I F S ≤ 1 := by
  classical
  calc
    rank I F S ≤ ({i} : Finset ι).card :=
      id_bound (singleton_subset_iff.mpr hi) (fun a ha => ⟨i, mem_singleton_self i, sub ha⟩)
    _ = 1 := card_singleton _

theorem deletion_eq (sub : S ⊆ U) :
    Q I F W x (U \ S) =
      Q I F W x U - lost I F W x U S - 19 * (S.card : ℝ) / 4 +
        21 * ((rank I F U : ℝ) - (rank I F (U \ S) : ℝ)) := by
  have sizes : U.card = S.card + (U \ S).card := by
    rw [card_sdiff_of_subset sub, Nat.add_sub_of_le (card_le_card sub)]
  unfold Q
  rw [sizes, Nat.cast_add, cost_delete I F W x U S]
  have removed (a b c d e f : ℝ) :
      19 * b / 4 + c - 21 * e =
        19 * (a + b) / 4 + (d + c) - 21 * f - d - 19 * a / 4 + 21 * (f - e) := by
    ring
  exact removed _ _ _ _ _ _

theorem Minimal.deletion_of_min (h : Minimal I F W x U) : Deletion I F W x U := by
  intro S sub ne k budget
  have smaller : U \ S ⊂ U := by
    obtain ⟨a, ha⟩ := ne
    exact ⟨sdiff_subset, fun le => (mem_sdiff.mp (le (sub ha))).2 ha⟩
  refine ⟨h.smaller _ smaller, deletion_eq sub, ?_⟩
  have r := (restore (covered_of_trace h.traces) sub).trans (Nat.add_le_add_left budget _)
  have cast : (rank I F U : ℝ) ≤ (rank I F (U \ S) : ℝ) + (k : ℝ) := by exact_mod_cast r
  rw [deletion_eq sub]
  linarith only [cast, h.neg]

end CriticalJoin.Terminal
