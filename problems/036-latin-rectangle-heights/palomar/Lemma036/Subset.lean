module

public import Lemma036.Decay

@[expose] public section

open Finset
namespace LatinGrid

theorem geometric_budget {s : ℕ} (hs : 0 < s) (a : Finset ℕ) :
    (∑ j ∈ a, 1 / (scaleUp s)^j) ≤ (s:ℚ)+1 := by
  have hp := scale_pos s
  have eq (t : ℕ) :
      (∑ j ∈ range t, 1 / (scaleUp s)^j) = (s+1:ℚ) - (s+1:ℚ) / (scaleUp s)^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,ih,pow_succ]
      have hu : (s:ℚ) * scaleUp s = s+1 := by
        unfold scaleUp
        field_simp
      field_simp
      linarith only [hu]
  let t := a.sup id + 1
  have h : a ⊆ range t := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  refine (sum_le_sum_of_subset_of_nonneg h (by intros; positivity)).trans ?_
  rw [eq]
  exact sub_le_self _ (by positivity)

theorem weighted_subsets {ι : Type} {s : ℕ} (hs : 0 < s) (A : Finset ι)
    (d : ι → ℕ) (hi : Set.InjOn d ↑A) :
    (∑ E ∈ A.powerset, (1 / (2:ℚ)^(20*s)) * (1 / scaleUp s ^ (∑ j ∈ E, d j))) ≤
      costBit s := by
  let w j := 1 / scaleUp s ^ d j
  have hp := scale_pos s
  have e (E : Finset ι) : 1 / scaleUp s ^ (∑ j ∈ E, d j) = ∏ j ∈ E, w j := by
    unfold w
    rw [prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum]
  have ht : ∑ j ∈ A, w j ≤ (↑(s+1:ℕ):ℚ) := by
    have h := geometric_budget hs (A.image d)
    rw [sum_image hi] at h
    rw [Nat.cast_add,Nat.cast_one]
    exact h
  simp_rw [e]
  rw [← mul_sum,← prod_one_add]
  apply (mul_le_mul_of_nonneg_left (growth A w (by unfold w; intros; positivity)
    (s+1) ht) (by positivity : (0:ℚ) ≤ 1/2^(20*s))).trans
  unfold costBit
  rw [div_mul_eq_mul_div₀,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem subset_spill {ι α : Type} [Fintype α] [Nonempty α]
    {s : ℕ} (hs : 0 < s) (A : Finset ι) (d : ι → ℕ) (hi : Set.InjOn d ↑A)
    (H : α → ι → Prop) [∀ a, DecidablePred (H a)]
    (h : ∀ E ⊆ A, E.card = s → odds (fun a => ∀ j ∈ E, H a j) ≤
      (1 / (2:ℚ)^(20*s)) * (1 / scaleUp s ^ (∑ j ∈ E, d j))) :
    odds (fun a => s ≤ (A.filter (H a)).card) ≤ costBit s := by
  let P (E : Finset ι) (a : α) := E.card = s ∧ ∀ j ∈ E, H a j
  refine le_trans (odds_mono ?_) ((odds_union A.powerset P).trans
    (le_trans ?_ (weighted_subsets hs A d hi)))
  · intro a ha
    obtain ⟨E,he,hs'⟩ := exists_subset_card_eq ha
    exact ⟨E,mem_powerset.mpr (he.trans (filter_subset _ _)),hs',
      fun _ hj => (mem_filter.mp (he hj)).2⟩
  · refine sum_le_sum fun E he => ?_
    by_cases hcard : E.card = s
    · exact (odds_mono fun _ h' => h'.2).trans (h E (mem_powerset.mp he) hcard)
    · have hp := scale_pos s
      exact odds_le (by positivity) (fun _ h' => False.elim (hcard h'.1))

end LatinGrid
