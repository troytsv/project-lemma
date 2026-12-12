import FiniteSmall
import Prime19

open Finset

namespace Prime019

/-- No physical progression-free six-set exists over a field of prime order at most 17. -/
theorem noSixAtMost17 {p : ℕ} [Fact p.Prime] (hp : p ≤ 17) (A : Finset (ZMod p)) :
    A.card = 6 → ¬ ProgressionFree A := by
  intro hc hf
  obtain ⟨B, hB, hz, ho, hfB, _, _⟩ := normalize hc hf
  obtain ⟨ys, hys, rfl, hb⟩ := ordered_tail hB hz ho
  exact Bool.false_ne_true ((not_badAP hb hfB).symm.trans
    (no_normalized_through17 Fact.out hp hys))

instance prime23Fact : Fact (Nat.Prime 23) := ⟨by norm_num⟩

def winner23 : Finset (ZMod 23) := pointSet 23 [0, 1, 3, 4, 11, 16]

/-- The displayed six-set is admissible and attains 21 reflections. -/
theorem winner23_spec : winner23.card = 6 ∧ ProgressionFree winner23 ∧
    (reflections winner23).card = 21 := by
  unfold ProgressionFree
  decide +kernel

private theorem checkedShapes23 : shapes23.all (fun row =>
    decide ((row.2.1 : ZMod 23) ≠ 0 ∧
      pointSet 23 row.2.2 = winner23.image (affine row.1 row.2.1))) = true := by
  decide +kernel

theorem normalized_shape23 {xs : List ℕ} {t d : ℕ} (hm : (t, d, xs) ∈ shapes23) :
    HasAffineShape (pointSet 23 xs) winner23 := by
  have h := of_decide_eq_true (List.all_eq_true.mp checkedShapes23 _ hm)
  exact ⟨t, d, h.1, h.2⟩

/-- Among physical progression-free six-sets over the prime field of order 23, the minimum
reflection count is 21, and only the affine orbit of the displayed six-set attains it. -/
theorem complete23 (A : Finset (ZMod 23)) (hc : A.card = 6) (hf : ProgressionFree A) :
    21 ≤ (reflections A).card ∧
      ((reflections A).card = 21 ↔ HasAffineShape A winner23) := by
  obtain ⟨B, hB, hz, ho, hfB, hr, hAB⟩ := normalize hc hf
  obtain ⟨ys, hys, rfl, hb⟩ := ordered_tail hB hz ho
  obtain ⟨hlow, heq⟩ := normalized23 hys (not_badAP hb hfB)
  have hcount := hr.symm.trans (count_reflections hb)
  refine ⟨hcount ▸ hlow, fun he => ?_, fun hs => ?_⟩
  · obtain ⟨t, d, htd⟩ := heq (hcount.symm.trans he)
    exact shape_trans hAB (normalized_shape23 htd)
  · obtain ⟨t, d, hd, rfl⟩ := hs
    rw [reflections_image, card_image_of_injective _ (affine_inj t hd)]
    exact winner23_spec.2.2

/-- An affine image of the winner automatically has the physical cardinality and admissibility. -/
theorem exact23 (A : Finset (ZMod 23)) :
    (A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 21) ↔ HasAffineShape A winner23 := by
  constructor
  · rintro ⟨hc, hf, hn⟩
    exact (complete23 A hc hf).2.mp hn
  · rintro ⟨t, d, hd, rfl⟩
    rw [card_image_of_injective _ (affine_inj t hd), reflections_image,
      card_image_of_injective _ (affine_inj t hd)]
    exact ⟨winner23_spec.1, free_image hd winner23_spec.2.1, winner23_spec.2.2⟩

/-- The only prime orders at most 23 admitting progression-free six-sets are 19 and 23. -/
theorem existsSmallIff {p : ℕ} [Fact p.Prime] (hp : p ≤ 23) :
    (∃ A : Finset (ZMod p), A.card = 6 ∧ ProgressionFree A) ↔ p = 19 ∨ p = 23 := by
  constructor
  · rintro ⟨A, hc, hf⟩
    have h : 18 ≤ p := by
      by_contra! h
      exact noSixAtMost17 (by omega) A hc hf
    have hprime : p.Prime := Fact.out
    interval_cases p <;> (norm_num at hprime) <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨winner19, winner19_spec.1, winner19_spec.2.1⟩
    · exact ⟨winner23, winner23_spec.1, winner23_spec.2.1⟩

end Prime019

