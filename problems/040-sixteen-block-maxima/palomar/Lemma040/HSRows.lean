module

public import Lemma040.HSDefs
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Heavy16
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {A B : Family} {w v : Weight} {S : Mask}

/-- Sum the loads on any set of labels. This holds even if the set is not a mask. -/
theorem on_labels (h : Scaled A w v) (T : Mask) (sub : T ⊆ range 16) :
    (∑ S ∈ A, ((T ∩ S).card : ℝ) * v S) ≤ (T.card : ℝ)*36 := by
  calc
    _ = ∑ S ∈ A, ∑ i ∈ T, if i ∈ S then v S else 0 := by
      apply sum_congr rfl
      intro S _
      have he : T.filter (fun i => i ∈ S) = T ∩ S := by ext; simp
      rw [← sum_filter, he, sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ T, ∑ S ∈ A, if i ∈ S then v S else 0 := sum_comm
    _ ≤ ∑ _i ∈ T, (36 : ℝ) := sum_le_sum fun i hi => h.cap i (sub hi)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem incidences (h : Scaled A w v) : (∑ S ∈ A, (S.card : ℝ)*v S) ≤ 576 := by
  have e : (∑ S ∈ A, ((range 16 ∩ S).card : ℝ)*v S) =
      ∑ S ∈ A, (S.card : ℝ)*v S := by
    refine sum_congr rfl ?_
    intro S hs
    rw [inter_eq_right.mpr (h.sub S hs)]
  have r := on_labels h (range 16) (Subset.refl _)
  rw [e,card_range,Nat.cast_ofNat] at r
  linarith only [r]

/-- Every ambient mask, including a mask of zero weight, gives this estimate.
One contact per column pays 123, and any subset of extra contacts can be retained. -/
theorem row (h : Scaled A w v) (hs : S ∈ A) (b : B ⊆ A) :
    123 + (∑ T ∈ B, contact S T * v T) ≤ (S.card : ℝ)*36 := by
  have nonneg : ∀ T ∈ A, 0 ≤ contact S T * v T := by
    intro T ht
    have hc : (1 : ℝ) ≤ ((S ∩ T).card : ℝ) := by
      exact_mod_cast (card_pos.mpr (h.meet S hs T ht))
    exact mul_nonneg (sub_nonneg.mpr hc) (h.nonneg T ht)
  calc
    _ ≤ 123 + ∑ T ∈ A, contact S T * v T := by
      apply add_le_add le_rfl
      exact sum_le_sum_of_subset_of_nonneg b fun T ht _ => nonneg T ht
    _ = ∑ T ∈ A, ((S ∩ T).card : ℝ)*v T := by
      rw [← h.total,← sum_add_distrib]
      apply sum_congr rfl
      intro T _
      unfold contact
      rw [sub_mul, one_mul, add_comm, sub_add_cancel]
    _ ≤ _ := on_labels h S (h.sub S hs)

theorem size (h : Scaled A w v) (hs : S ∈ A) : 4 ≤ S.card := by
  have cost := row h hs (empty_subset A)
  rw [sum_empty] at cost
  by_contra small
  have hc : (S.card : ℝ) ≤ 3 := by exact_mod_cast (show S.card ≤ 3 by omega)
  linarith only [cost,hc]

theorem self (h : Scaled A w v) (hs : S ∈ A) :
    123 + ((S.card : ℝ)-1)*v S ≤ (S.card : ℝ)*36 := by
  have c := row h hs (singleton_subset_iff.mpr hs)
  rwa [sum_singleton, contact, inter_self] at c

theorem cap4 (h : Scaled A w v) (hs : S ∈ A) (s : S.card = 4) : v S ≤ 7 := by
  have c := self h hs
  rw [s,Nat.cast_ofNat] at c
  linarith only [c]

theorem cap5 (h : Scaled A w v) (hs : S ∈ A) (s : 5 ≤ S.card) :
    4*v S ≤ 57 + ((S.card : ℝ)-5)*v S := by
  have c := self h hs
  by_cases high : 9 ≤ S.card
  · have h9 : (9 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast high
    have q := mul_le_mul_of_nonneg_right h9 (h.nonneg S hs)
    rw [sub_mul]
    linarith only [q]
  · have d : S.card = 5 ∨ S.card = 6 ∨ S.card = 7 ∨ S.card = 8 := by omega
    rcases d with he|he|he|he <;> rw [he,Nat.cast_ofNat] at c ⊢ <;> linarith only [c]

end Heavy16
