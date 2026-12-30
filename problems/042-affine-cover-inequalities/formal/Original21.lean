import Trace21
import Outer21
import ELExact
import Meeting21

/-!
Pass from the trace inequality to a fractional cover on its original IDs,
then specialize to schedules on actual people and meeting indices.
-/
namespace CriticalJoin.Greedy
open Finset Restrict RealPrice
set_option autoImplicit false
universe u v

/-- Arbitrary real loads at least one on W. The incidence map may repeat
values and contain elements outside W. Only weights on I are constrained. -/
theorem rank21 {α : Type u} {ι : Type v} [DecidableEq α]
    {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}
    (nn : ∀ i ∈ I, 0 ≤ x i)
    (load : ∀ a ∈ W, 1 ≤ ∑ i ∈ I, if a ∈ F i then x i else 0) :
    21 * (rank I F W : ℝ) ≤ 20 * mass I x + 4 * (W.card : ℝ) := by
  refine lift21 ?_ nn load
  intro J G U y n l
  exact exact21 trace21 n l

/-- A minimum cover by original IDs. A zero-weight ID is available to
the integral optimum just like any other member of I. -/
theorem original21 {α : Type u} {ι : Type v} [DecidableEq α]
    {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}
    (nn : ∀ i ∈ I, 0 ≤ x i)
    (load : ∀ a ∈ W, 1 ≤ ∑ i ∈ I, if a ∈ F i then x i else 0) :
    ∃ J ⊆ I, (∀ a ∈ W, ∃ i ∈ J, a ∈ F i) ∧
      (∀ i ∈ J, (F i ∩ W).Nonempty) ∧
      (∀ K ⊆ I, (∀ a ∈ W, ∃ i ∈ K, a ∈ F i) → J.card ≤ K.card) ∧
      21 * (J.card : ℝ) ≤ 20 * (∑ i ∈ I, x i) + 4 * (W.card : ℝ) := by
  have cv : Covered I F W := by
    intro a ha
    by_contra miss
    have zero : (∑ i ∈ I, if a ∈ F i then x i else 0) = 0 :=
      sum_eq_zero fun i hi => ite_eq_right fun h => miss ⟨i, hi, h⟩
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) ((load a ha).trans_eq zero)
  obtain ⟨J, sub, ct, hits⟩ := choose_ids (I := I) (F := F) (V := W) cv
  refine ⟨J, Subset.trans sub (filter_subset _ _), hits, ?_, ?_, ?_⟩
  · exact fun i hi => (mem_filter.mp (sub hi)).2
  · exact fun _ s h => ct.trans_le (id_bound s h)
  · rw [ct]
    exact rank21 nn load

/-- A t-cover by meetings of size k on P. Different indices may have
identical attendance. No extra incidence or positivity law is assumed. -/
theorem schedule21 {α : Type u} {ι : Type v}
    (P : Finset ι) (M : Finset α) (B : α → Finset ι)
    {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hk : k < P.card)
    (seats : ∀ a ∈ M, B a ⊆ P ∧ (B a).card = k)
    (all_t : ∀ T ⊆ P, T.card = t → ∃ a ∈ M, T ⊆ B a) :
    21 * (P.card - k) * (t + 1) ≤ 20 * P.card + 4 * M.card * (P.card - k) := by
  classical
  refine meeting21 ?_ P M B ht htk hk seats all_t
  intro I F W x n l
  exact exact21 trace21 n l

/-- The variant counting only attendees who are in P. -/
theorem schedule21_on {α : Type u} {ι : Type v} [DecidableEq ι]
    (P : Finset ι) (M : Finset α) (B : α → Finset ι)
    {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hk : k < P.card)
    (seats : ∀ a ∈ M, (B a ∩ P).card = k)
    (all_t : ∀ T ⊆ P, T.card = t → ∃ a ∈ M, T ⊆ B a) :
    21 * (P.card - k) * (t + 1) ≤ 20 * P.card + 4 * M.card * (P.card - k) := by
  classical
  refine meeting21_on ?_ P M B ht htk hk seats all_t
  intro I F W x n l
  exact exact21 trace21 n l

end CriticalJoin.Greedy
