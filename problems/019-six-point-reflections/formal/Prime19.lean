import Physical
import Finite19

open Finset

namespace Prime019

instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

def winner19 : Finset (ZMod 19) := {0, 1, 3, 12, 14, 15}

theorem winner19_spec : winner19.card = 6 ∧ ProgressionFree winner19 ∧
    (reflections winner19).card = 18 := by
  unfold ProgressionFree
  decide +kernel

private theorem checkedShapes19 : shapes19.all (fun row =>
    decide ((row.1 : ZMod 19) ≠ 0 ∧ pointSet 19 row.2 = winner19.image (affine 0 row.1))) = true := by
  decide +kernel

theorem normalized_shape19 {xs : List ℕ} {d : ℕ} (hm : (d,xs) ∈ shapes19) :
    HasAffineShape (pointSet 19 xs) winner19 := by
  have h := of_decide_eq_true (List.all_eq_true.mp checkedShapes19 _ hm)
  exact ⟨0, d, h.1, h.2⟩

/-- Every progression-free six-set modulo 19 attains 18 and is in the same affine class. -/
theorem complete19 (A : Finset (ZMod 19)) (hc : A.card = 6) (hf : ProgressionFree A) :
    (reflections A).card = 18 ∧ HasAffineShape A winner19 := by
  obtain ⟨B, hB, hz, ho, hfB, hr, hAB⟩ := normalize hc hf
  obtain ⟨ys, hys, rfl, hb⟩ := ordered_tail hB hz ho
  obtain ⟨hn, d, hd⟩ := normalized19 hys (not_badAP hb hfB)
  refine ⟨?_, shape_trans hAB (normalized_shape19 hd)⟩
  rw [← hr, count_reflections hb, hn]

/-- The converse also verifies the physical hypotheses and exact reflection count. -/
theorem exact19 (A : Finset (ZMod 19)) :
    (A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 18) ↔ HasAffineShape A winner19 := by
  constructor
  · rintro ⟨hc, hf, _⟩
    exact (complete19 A hc hf).2
  · rintro ⟨t,d,hd,rfl⟩
    rw [card_image_of_injective _ (affine_inj t hd), reflections_image,
      card_image_of_injective _ (affine_inj t hd)]
    exact ⟨winner19_spec.1, free_image hd winner19_spec.2.1, winner19_spec.2.2⟩

#print axioms complete19
#print axioms exact19

end Prime019
