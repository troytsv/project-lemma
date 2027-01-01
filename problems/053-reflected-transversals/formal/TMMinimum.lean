import TMDelete

namespace CriticalJoin.Terminal
open Finset RealPrice Restrict Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U V S : Finset α} {x : ι → ℝ}

theorem Q_empty (I : Finset ι) (F : ι → Finset α) (W : Finset α) (x : ι → ℝ) :
    Q I F W x ∅ = 0 := by
  have zero : rank I F ∅ = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact id_bound (I := I) (F := F) (J := ∅) (V := ∅) (empty_subset _)
      (fun a ha => (notMem_empty a ha).elim)
  have none : active I F ∅ = ∅ := by ext i; simp [mem_active]
  delta Q
  delta RealPrice.cost
  rw [zero, none, Finset.sum_empty]
  norm_num

/-- A point which does not drop the rank costs at least 19/4 from the potential.
This also applies on a residual set whose own potential is nonnegative. -/
theorem critical_of_small (tr : Traces I F W x U) (small : Q I F W x U < 19 / 4)
    (safe : ∀ a ∈ U, 0 ≤ Q I F W x (U.erase a)) : Critical I F U := by
  intro a ha
  have cv := covered_of_trace tr
  obtain ⟨i, hi, hit⟩ := cv a ha
  have sub : ({a} : Finset α) ⊆ U := singleton_subset_iff.mpr ha
  have restoreOne := (restore cv sub).trans
    (Nat.add_le_add_left (via_one hi (singleton_subset_iff.mpr hit)) _)
  have eq := deletion_eq (I := I) (F := F) (W := W) (x := x) sub
  have del : U \ {a} = U.erase a := by ext b; simp [and_comm]
  rw [del] at restoreOne
  rw [del, card_singleton, Nat.cast_one] at eq
  apply le_antisymm _ restoreOne
  by_contra hn
  have ge : (rank I F U : ℝ) ≤ (rank I F (U.erase a) : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ (not_le.mp hn)
  linarith only [eq, small, ge, lost_nonneg tr {a}, safe a ha]

theorem Minimal.failure (h : Minimal I F W x U) : Failure I F W x U := by
  have cv := covered_of_trace h.traces
  have crit := critical_of_small h.traces (h.neg.trans (by norm_num))
    (fun a ha => h.smaller _ (erase_ssubset ha))
  refine ⟨h, ?_, cv, h.unsplit_of_min, crit, critical_order cv crit h.unsplit_of_min,
    h.deletion_of_min⟩
  by_contra empty
  have e := not_nonempty_iff_eq_empty.mp empty
  have neg := h.neg
  rw [e, Q_empty] at neg
  exact lt_irrefl _ neg

/-- A given negative trace set contains an inclusion-minimal failure on the same IDs. -/
theorem minimize (tr : Traces I F W x U) (neg : Q I F W x U < 0) :
    ∃ V ⊆ U, Failure I F W x V := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases smaller : ∀ V ⊂ U, 0 ≤ Q I F W x V
    · exact ⟨U, Subset.rfl, (Minimal.mk tr neg smaller).failure⟩
    obtain ⟨V, bad⟩ := not_forall.mp smaller
    obtain ⟨ss, fail⟩ := not_imp.mp bad
    obtain ⟨T, sub, h⟩ := ih V ss (restrict_trace tr ss.1) (lt_of_not_ge fail)
    exact ⟨T, Subset.trans sub ss.1, h⟩

/-- The rank on the active IDs in the greedy interface agrees with the fixed one. -/
theorem failure_iff :
    ¬ TraceInput I F W x ↔ ∃ U, Failure I F W x U := by
  constructor
  · intro no
    unfold TraceInput at no
    obtain ⟨U, bad⟩ := not_forall.mp no
    obtain ⟨tr, fail⟩ := not_imp.mp bad
    rw [live_rank (covered_of_trace tr)] at fail
    obtain ⟨V, _, h⟩ := minimize tr (sub_neg.mpr (lt_of_not_ge fail))
    exact ⟨V, h⟩
  · rintro ⟨U, h⟩ valid
    have bound := valid U h.traces
    rw [live_rank h.covered] at bound
    exact (not_lt_of_ge (sub_nonneg.mpr bound)) h.neg

end CriticalJoin.Terminal
