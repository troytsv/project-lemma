module

public import Lemma028.ReflectionCore

@[expose] public section

namespace Reflection019

private def unitAnchor (i : Fin 4) : ℤ :=
  (![0, 0, 2, 5] : Fin 4 → ℤ) i

private def shapeCheck (xs : List ℤ) : Bool :=
  ([(0 : Fin 4), 1, 2, 3]).any fun i =>
    xs.any fun a => xs.any fun b =>
      let d := b - a
      let t := a - d * unitAnchor i
      (a != b) && decide (xs.toFinset = (extremalShape i).image (affine t d))

private theorem shapeCheck_sound {xs : List ℤ} (h : shapeCheck xs = true) :
    ∃ i : Fin 4, HasAffineShape xs.toFinset (extremalShape i) := by
  simp only [shapeCheck, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq] at h
  obtain ⟨i, _, a, _, b, _, hne, heq⟩ := h
  exact ⟨i, a - (b - a) * unitAnchor i, b - a, sub_ne_zero.mpr hne.symm, heq⟩

private theorem shapeCheck_complete {xs : List ℤ} {i : Fin 4}
    (h : HasAffineShape xs.toFinset (extremalShape i)) : shapeCheck xs = true := by
  obtain ⟨t, d, hd, heq⟩ := h
  have hi : i ∈ ([(0 : Fin 4), 1, 2, 3] : List (Fin 4)) := by
    fin_cases i <;> decide
  have hu : unitAnchor i ∈ extremalShape i := by fin_cases i <;> decide
  have hv : unitAnchor i + 1 ∈ extremalShape i := by fin_cases i <;> decide
  let a := affine t d (unitAnchor i)
  let b := affine t d (unitAnchor i + 1)
  have ha : a ∈ xs := by
    rw [← List.mem_toFinset, heq]
    exact Finset.mem_image_of_mem _ hu
  have hb : b ∈ xs := by
    rw [← List.mem_toFinset, heq]
    exact Finset.mem_image_of_mem _ hv
  have hd' : b - a = d := by dsimp [a, b, affine]; ring
  have ht' : a - (b - a) * unitAnchor i = t := by rw [hd']; dsimp [a, affine]; ring
  have hne : a ≠ b := by omega
  simp only [shapeCheck, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  exact ⟨i, hi, a, ha, b, hb, hne, by rw [ht', hd', heq]⟩

private def containsProgression (xs : List ℤ) : Bool :=
  xs.any fun a => xs.any fun b => (a != b) && xs.contains (2 * b - a)

private theorem containsProgression_iff {xs : List ℤ} :
    containsProgression xs = true ↔ ¬ProgressionFree xs.toFinset := by
  simp only [containsProgression, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
    List.contains_iff_mem]
  constructor
  · rintro ⟨a, ha, b, hb, hne, hc⟩ hf
    exact hne (hf a (by simpa using ha) b (by simpa using hb) (2 * b - a)
      (by simpa using hc) (by omega))
  · intro h
    unfold ProgressionFree at h
    push Not at h
    obtain ⟨a, ha, b, hb, c, hc, habc, hab⟩ := h
    have hc' : 2 * b - a = c := by omega
    exact ⟨a, by simpa using ha, b, by simpa using hb, hab, by simpa [hc'] using hc⟩

private def reflectionList (xs : List ℤ) : List ℤ :=
  xs.flatMap fun a => xs.map fun b => 2 * a - b

private theorem reflectionList_toFinset (xs : List ℤ) :
    (reflectionList xs).toFinset = reflections xs.toFinset := by
  ext z
  simp [reflectionList, mem_reflections]

/-- Check a list of physical coordinates. Its order and multiplicities are immaterial. -/
def lineCheck (xs : List ℤ) : Bool :=
  if xs.dedup.length != 6 then true
  else
    let size := (reflectionList xs).dedup.length
    if size > 26 then true
    else if containsProgression xs then true
    else (size == 26) && shapeCheck xs

/-- A passing list satisfies the exact physical six-point disjunction. -/
theorem lineCheck_sound {xs : List ℤ} (h : lineCheck xs = true) :
    xs.toFinset.card ≠ 6 ∨ ¬ProgressionFree xs.toFinset ∨
    (reflections xs.toFinset).card > 26 ∨
    ((reflections xs.toFinset).card = 26 ∧
      ∃ i : Fin 4, HasAffineShape xs.toFinset (extremalShape i)) := by
  simp only [lineCheck, ← List.card_toFinset, reflectionList_toFinset] at h
  split at h
  · exact Or.inl (bne_iff_ne.mp ‹_›)
  split at h
  · exact Or.inr (Or.inr (Or.inl ‹_›))
  split at h
  · exact Or.inr (Or.inl (containsProgression_iff.mp ‹_›))
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact Or.inr (Or.inr (Or.inr ⟨h.1, shapeCheck_sound h.2⟩))

end Reflection019
