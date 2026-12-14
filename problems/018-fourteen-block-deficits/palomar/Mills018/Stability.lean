module
public import Mills017.Classification
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Finset L14 Filter

namespace Mills018

private def feasible (s : Finset Edge) : Set (Edge → ℝ) :=
  { w | ∀ p, w p ∈ Set.Icc 0 1 } ∩ { w | ∀ i, load s w i ≤ 1 }

private theorem feasible_compact (s : Finset Edge) : IsCompact (feasible s) := by
  classical
  have hload (i : Fin 14) : Continuous (fun w : Edge → ℝ => load s w i) := by
    unfold load
    apply continuous_finsetSum s
    intro p _
    by_cases hp : i ∈ p
    · simpa only [ite_eq_left hp] using (continuous_apply p : Continuous fun w : Edge → ℝ => w p)
    · simpa only [ite_eq_right hp] using (continuous_const : Continuous fun _ : Edge → ℝ => (0 : ℝ))
  unfold feasible
  apply (isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
  simpa only [Set.ofPred_forall] using
    (isClosed_iInter fun i : Fin 14 => isClosed_le (hload i) continuous_const)

private theorem exists_mass_max (s : Finset Edge) :
    ∃ w ∈ feasible s, ∀ v ∈ feasible s, (∑ p ∈ s, v p) ≤ ∑ p ∈ s, w p := by
  have hzero : (fun _ : Edge => (0 : ℝ)) ∈ feasible s := by
    exact ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun i => by simp [load]⟩
  have hm : Continuous (fun w : Edge → ℝ => ∑ p ∈ s, w p) :=
    continuous_finsetSum _ fun p _ => continuous_apply p
  obtain ⟨w, hw, hmax⟩ := (feasible_compact s).exists_isMaxOn ⟨_, hzero⟩ hm.continuousOn
  exact ⟨w, hw, fun v hv => hmax hv⟩

private theorem copy_of_large_mass (s : Finset Edge) (hi : Intersecting s)
    (w : Edge → ℝ) (hw : w ∈ feasible s) (hm : 23 / 7 ≤ (∑ p ∈ s, w p)) :
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ witness, e.finsetCongr p ∈ s := by
  classical
  let a : ℝ := (23 / 7) / (∑ p ∈ s, w p)
  have hmass : 0 < (∑ p ∈ s, w p) := lt_of_lt_of_le (by norm_num) hm
  have ha : 0 < a := div_pos (by norm_num) hmass
  have ha1 : a ≤ 1 := (div_le_one hmass).2 hm
  have hwnonneg (p : Edge) : 0 ≤ w p := (hw.1 p).1
  let t := s.filter fun p => 0 < w p
  have ht : t ⊆ s := filter_subset _ _
  have heq (f : Edge → ℝ) (hf : ∀ p, w p = 0 → f p = 0) :
      (∑ p ∈ t, f p) = ∑ p ∈ s, f p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    split_ifs with hp
    · rfl
    · rw [hf p (le_antisymm (le_of_not_gt hp) (hwnonneg p))]
  have hscaled (i : Fin 14) : load t (fun p => a * w p) i = a * load s w i := by
    unfold load
    rw [heq _ (by intro p hp; simp [hp]), mul_sum]
    apply sum_congr rfl
    intro p _
    split_ifs <;> simp
  obtain ⟨e, hcopy, _⟩ := Mills017.barker_unique t (fun p => a * w p)
    (fun p hp q hq => hi p (ht hp) q (ht hq))
    (fun p hp => mul_pos ha (mem_filter.mp hp).2)
    (fun i => by
      rw [hscaled]
      exact (mul_le_mul_of_nonneg_left (hw.2 i) ha.le).trans (by simpa using ha1))
    (by rw [heq _ (by intro p hp; simp [hp]), ← mul_sum]; exact div_mul_cancel₀ _ (ne_of_gt hmass))
  refine ⟨e, fun p hp => ht ?_⟩
  rw [hcopy]
  exact mem_map.mpr ⟨p, hp, rfl⟩

private theorem eventually_copy_on (s : Finset Edge) :
    ∀ᶠ k : ℕ in atTop, ∀ n : Edge → ℕ, Intersecting s →
      (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k) →
      23 * k ≤ 7 * (∑ p ∈ s, n p) + 7 →
      ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ witness, e.finsetCongr p ∈ s := by
  classical
  by_cases hi : Intersecting s
  · by_cases hc : ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ witness, e.finsetCongr p ∈ s
    · exact Eventually.of_forall fun _ _ _ _ _ => hc
    obtain ⟨w, hw, hmax⟩ := exists_mass_max s
    have hgap : 0 < 23 / 7 - ∑ p ∈ s, w p := by
      exact sub_pos.mpr (lt_of_not_ge fun hm => hc (copy_of_large_mass s hi w hw hm))
    obtain ⟨K, hK⟩ := exists_nat_gt (max 0 (1 / (23 / 7 - ∑ p ∈ s, w p)))
    filter_upwards [eventually_ge_atTop K] with k hk n _ hcap hmass
    have hKk : (K : ℝ) ≤ k := by exact_mod_cast hk
    have hkpos : 0 < (k : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hK).trans_le hKk
    let v (p : Edge) : ℝ := if p ∈ s then (n p : ℝ) / k else 0
    have hv (p : Edge) : 0 ≤ v p := by
      unfold v
      split_ifs
      · positivity
      · exact le_rfl
    have hmul (f : Edge → ℝ) :
        (∑ p ∈ s, f p * v p) * k = ∑ p ∈ s, f p * n p := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [mul_assoc]
      simp [v, hp, ne_of_gt hkpos]
    have hload (i : Fin 14) : load s v i ≤ 1 := by
      have hm := hmul (fun p => if i ∈ p then 1 else 0)
      have hcast : (∑ p ∈ s, if i ∈ p then (n p : ℝ) else 0) ≤ k := by
        exact_mod_cast hcap i
      simp only [ite_mul, one_mul, zero_mul] at hm
      rw [← div_self (ne_of_gt hkpos) (a := (k : ℝ))]
      apply (le_div_iff₀ hkpos).mpr
      simpa only [load, hm] using hcast
    have hvf : v ∈ feasible s := by
      refine ⟨fun p => ⟨hv p, ?_⟩, hload⟩
      by_cases hp : p ∈ s
      · obtain ⟨i, hii⟩ := hi p hp p hp
        have hip := (mem_inter.mp hii).1
        exact (by
          calc
            v p = (if i ∈ p then v p else 0) := (ite_eq_left hip).symm
            _ ≤ load s v i := single_le_sum (f := fun q => if i ∈ q then v q else 0)
              (fun q _ => by split_ifs <;> simp [hv]) hp
            _ ≤ 1 := hload i)
      · simp [v, hp]
    have hm := hmul (fun _ => 1)
    simp only [one_mul] at hm
    have hupper : (∑ p ∈ s, (n p : ℝ)) ≤ (∑ p ∈ s, w p) * k := by
      rw [← hm]
      exact mul_le_mul_of_nonneg_right (hmax v hvf) hkpos.le
    have hreal : 23 * (k : ℝ) ≤ 7 * (∑ p ∈ s, (n p : ℝ)) + 7 := by exact_mod_cast hmass
    have hstrict := (div_lt_iff₀ hgap).mp ((lt_of_le_of_lt (le_max_right _ _) hK).trans_le hKk)
    exfalso
    nlinarith
  · exact Eventually.of_forall fun _ _ hs => (hi hs).elim

/-- An integer cover within one point of the fractional benchmark eventually contains
a labelled Barker copy. The cutoff is uniform over all fourteen-vertex supports. -/
theorem eventual_copy : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (s : Finset L14.Edge) (n : L14.Edge → ℕ), L14.Intersecting s →
    (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k) →
    23 * k ≤ 7 * (∑ p ∈ s, n p) + 7 →
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ L14.witness, e.finsetCongr p ∈ s := by
  obtain ⟨K, h⟩ := eventually_atTop.mp (eventually_all.mpr eventually_copy_on)
  exact ⟨K, fun k hk s => h k hk s⟩

end Mills018

#print axioms Mills018.eventual_copy
