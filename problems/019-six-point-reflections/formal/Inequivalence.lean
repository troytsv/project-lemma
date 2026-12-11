import Deletion

open Finset

namespace Reflection019

private def shapeMaximum : Fin 4 → ℤ := ![12, 10, 10, 11]

private theorem shapeMaximum_mem (i : Fin 4) : shapeMaximum i ∈ extremalShape i := by
  fin_cases i <;> decide

private theorem shape_bounds (i : Fin 4) :
    ∀ z ∈ extremalShape i, 0 ≤ z ∧ z ≤ shapeMaximum i := by
  fin_cases i <;> decide +kernel

private theorem normalized_shapes_distinct : ∀ i j : Fin 4, i ≠ j →
    extremalShape i ≠ (extremalShape j).image (affine 0 1) ∧
    extremalShape i ≠ (extremalShape j).image (affine (shapeMaximum i) (-1)) := by
  decide +kernel

/-- No two representatives are related by a nonzero integer affine transformation. -/
theorem extremalShape_pairwise_int :
    Pairwise fun i j : Fin 4 => ¬ HasAffineShape (extremalShape i) (extremalShape j) := by
  intro i j hij he
  obtain ⟨t, d, _, hs⟩ := he
  obtain ⟨u, hu, hv⟩ := extremalShape_unit i
  rw [hs] at hu hv
  obtain ⟨a, _, ha⟩ := mem_image.mp hu
  obtain ⟨b, _, hb⟩ := mem_image.mp hv
  have hd : d * (b - a) = 1 := by
    unfold affine at ha hb
    rw [mul_sub]
    omega
  have ht : t ∈ extremalShape i := by
    rw [hs]
    exact mem_image.mpr ⟨0, extremalShape_zero j, by simp [affine]⟩
  have hbound := shape_bounds i t ht
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with rfl | rfl
  · have hzero := extremalShape_zero i
    rw [hs] at hzero
    obtain ⟨z, hz, hze⟩ := mem_image.mp hzero
    have hz' := (shape_bounds j z hz).1
    have ht0 : t = 0 := by simp [affine] at hze; omega
    exact (normalized_shapes_distinct i j hij).1 (ht0 ▸ hs)
  · have htop := shapeMaximum_mem i
    rw [hs] at htop
    obtain ⟨z, hz, hze⟩ := mem_image.mp htop
    have hz' := (shape_bounds j z hz).1
    have htmax : t = shapeMaximum i := by simp [affine] at hze; omega
    exact (normalized_shapes_distinct i j hij).2 (htmax ▸ hs)

/-- The same distinction holds when rational translations and scales are permitted. -/
theorem extremalShape_pairwise_rat :
    Pairwise fun i j : Fin 4 =>
      ¬ HasAffineShape (asRational (extremalShape i)) (asRational (extremalShape j)) := by
  intro i j hij h
  exact extremalShape_pairwise_int hij ((extremalShape_cast_rat_iff (extremalShape i) j).mp h)

theorem affineShape_symm {A B : Finset ℚ} (h : HasAffineShape A B) : HasAffineShape B A := by
  obtain ⟨t, d, hd, hA⟩ := h
  refine ⟨-t / d, 1 / d, one_div_ne_zero hd, ?_⟩
  rw [hA, image_image]
  have he : affine (-t / d) (1 / d) ∘ affine t d = id := by
    funext a
    simp only [Function.comp_apply, affine, id_eq]
    field_simp
    ring
  rw [he, image_id]

theorem extremalShape_unique_rat {A : Finset ℚ} {i j : Fin 4}
    (hi : HasAffineShape A (asRational (extremalShape i)))
    (hj : HasAffineShape A (asRational (extremalShape j))) : i = j := by
  by_contra hij
  exact extremalShape_pairwise_rat hij (affineShape_trans (affineShape_symm hi) hj)

theorem extremalShape_unique_int {A : Finset ℤ} {i j : Fin 4}
    (hi : HasAffineShape A (extremalShape i)) (hj : HasAffineShape A (extremalShape j)) : i = j :=
  extremalShape_unique_rat ((extremalShape_cast_rat_iff A i).mpr hi)
    ((extremalShape_cast_rat_iff A j).mpr hj)

end Reflection019
