import TMMinimum

namespace CriticalJoin.Terminal
open Finset RealPrice Restrict Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U V S : Finset α} {x : ι → ℝ}

/-- The external local lower bound forces equality in the connected order estimate. -/
theorem Failure.tight (h : Failure I F W x U)
    (price : 0 ≤ cost (active I F U) (orig F W) x - 23 * (U.card : ℝ) / 4) :
    2 * rank I F U = U.card + 1 ∧ Odd U.card ∧
    cost (active I F U) (orig F W) x - 23 * (U.card : ℝ) / 4 < 21 / 2 := by
  have neg := h.neg
  unfold Q at neg
  have count (s r c : ℝ) (lo : 0 ≤ c - 23 * s / 4)
      (negQ : 19 * s / 4 + c - 21 * r < 0) : s < 2 * r := by
    linarith only [lo, negQ]
  have room (s r c : ℝ) (boundary : 2 * r = s + 1)
      (negQ : 19 * s / 4 + c - 21 * r < 0) : c - 23 * s / 4 < 21 / 2 := by
    linarith only [boundary, negQ]
  have gt : U.card < 2 * rank I F U := by
    exact_mod_cast (count _ _ _ price neg)
  have eq := h.order.antisymm gt
  have ce : 2 * (rank I F U : ℝ) = (U.card : ℝ) + 1 := by exact_mod_cast eq
  exact ⟨eq, ⟨rank I F U - 1, by omega⟩, room _ _ _ ce neg⟩

/-- A witnessed three-label trace discharges a full unit of rank, even with
other IDs carrying that very same trace. The upper bound uses their total price. -/
theorem Failure.delete_triple (h : Failure I F W x U)
    (eq : 2 * rank I F U = U.card + 1) (T : Finset α)
    (triple : T.card = 3 ∧ ∃ i ∈ I, F i ∩ U = T) :
    rank I F (U \ T) + 1 = rank I F U ∧
    2 * rank I F (U \ T) = (U \ T).card + 2 ∧
    2 < lost I F W x U T ∧
    0 ≤ Q I F W x (U \ T) ∧
    Q I F W x (U \ T) < 27 / 4 - lost I F W x U T ∧
    Q I F W x (U \ T) < 19 / 4 ∧
    Critical I F (U \ T) ∧ ¬ Unsplit I F (U \ T) := by
  obtain ⟨three, i, hi, hit⟩ := triple
  have sub : T ⊆ U := hit ▸ inter_subset_right
  have who : T ⊆ F i := hit ▸ inter_subset_left
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := ne
  have one := via_one hi who
  have drop : rank I F (U \ T) + 1 = rank I F U := by
    apply le_antisymm _ ((restore h.covered sub).trans (Nat.add_le_add_left one _))
    have inc : U \ T ⊆ U.erase a := by
      intro b hb
      obtain ⟨hu, outside⟩ := mem_sdiff.mp hb
      exact mem_erase.mpr ⟨fun e => outside (e.symm ▸ ha), hu⟩
    obtain ⟨J, sj, cj, covers⟩ := choose_ids (I := I) (F := F) (V := U.erase a)
      (h.covered.mono (erase_subset _ _))
    have bound : rank I F (U \ T) ≤ J.card :=
      id_bound (Subset.trans sj (filter_subset _ _)) (fun b hb => covers b (inc hb))
    exact (Nat.add_le_add_right (bound.trans cj.le) _).trans (h.critical a (sub ha)).le
  have order : 2 * rank I F (U \ T) = (U \ T).card + 2 := by
    have size := card_le_card sub
    rw [card_sdiff_of_subset sub]
    omega
  have dead_i : i ∈ dead I F U T :=
    mem_filter.mpr ⟨mem_active.mpr ⟨hi, a, sub ha, who ha⟩, hit.subset⟩
  have high := lost_gt_two h.traces dead_i
  obtain ⟨low, _, bill⟩ := h.deletion T sub ⟨a, ha⟩ 1 one
  rw [three] at bill
  have savings : Q I F W x (U \ T) < 27 / 4 - lost I F W x U T := by
    norm_num at bill
    linarith only [bill]
  have small : Q I F W x (U \ T) < 19 / 4 := by linarith only [savings, high]
  have critical : Critical I F (U \ T) := by
    apply critical_of_small (restrict_trace h.traces sdiff_subset) small
    intro b hb
    apply h.smaller
    exact ⟨Subset.trans (erase_subset _ _) sdiff_subset,
      fun back => notMem_erase b _ (back (mem_sdiff.mp hb).1)⟩
  refine ⟨drop, order, high, low, savings, small, critical, ?_⟩
  intro connected
  have b := critical_order (h.covered.mono sdiff_subset) critical connected
  omega

/-- These are the two triple premises of the cut theorem on the original I and F.
The assumptions are exactly the two bounds needed from local price counting. -/
theorem Failure.target_inputs (h : Failure I F W x U)
    (price : 0 ≤ cost (active I F U) (orig F W) x - 23 * (U.card : ℝ) / 4)
    (none : Odd U.card → (∀ i ∈ active I F U, (F i ∩ U).card ≤ 2) →
      21 / 2 ≤ cost (active I F U) (orig F W) x - 23 * (U.card : ℝ) / 4) :
    (∃ T : Finset α, T.card = 3 ∧ ∃ i ∈ I, F i ∩ U = T) ∧
    (∀ T : Finset α, (T.card = 3 ∧ ∃ i ∈ I, F i ∩ U = T) →
      Critical I F (U \ T) ∧ ¬ Unsplit I F (U \ T)) := by
  obtain ⟨eq, odd, small⟩ := h.tight price
  constructor
  · by_contra no
    apply (not_le.mpr small)
    apply none odd
    intro i hi
    have le := (h.traces.2.2.2.2.2 i hi).2.2.2
    have ne : (F i ∩ U).card ≠ 3 :=
      fun e => no ⟨F i ∩ U, e, i, (mem_active.mp hi).1, rfl⟩
    omega
  · intro T triple
    exact (h.delete_triple eq T triple).2.2.2.2.2.2

end CriticalJoin.Terminal
