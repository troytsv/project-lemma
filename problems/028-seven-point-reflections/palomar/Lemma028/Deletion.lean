module

public import Lemma028.ReflectionCore

@[expose] public section

open Finset
open scoped BigOperators

namespace Reflection019

private def reflectPair (q : ℚ × ℚ) : ℚ := 2 * q.1 - q.2

/-- The reflection values contributed by unequal pairs. -/
def offReflections (A : Finset ℚ) : Finset ℚ := A.offDiag.image reflectPair

theorem mem_offReflections {A : Finset ℚ} {r : ℚ} :
    r ∈ offReflections A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 2 * a - b = r := by
  simp only [offReflections, mem_image, Prod.exists, mem_offDiag, reflectPair]
  tauto

theorem offReflections_mono {A B : Finset ℚ} (h : A ⊆ B) :
    offReflections A ⊆ offReflections B := by
  intro r hr
  obtain ⟨a, ha, b, hb, hab, he⟩ := mem_offReflections.mp hr
  exact mem_offReflections.mpr ⟨a, h ha, b, h hb, hab, he⟩

theorem offReflections_pointSet {x : Fin 6 → ℚ} (hx : Function.Injective x) :
    offReflections (pointSet x) = offValues x := by
  ext r
  simp only [mem_offReflections, mem_offValues, mem_pointSet]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, he⟩
    exact ⟨i, j, fun h => hne (congrArg x h), he⟩
  · rintro ⟨i, j, hij, he⟩
    exact ⟨x i, ⟨i, rfl⟩, x j, ⟨j, rfl⟩, fun h => hij (hx h), he⟩

theorem progressionFree_mono {A B : Finset ℚ} (h : A ⊆ B) (hf : ProgressionFree B) :
    ProgressionFree A :=
  fun a ha b hb c hc he => hf a (h ha) b (h hb) c (h hc) he

theorem card_reflections_eq_card_add_offReflections {A : Finset ℚ}
    (hf : ProgressionFree A) : (reflections A).card = A.card + (offReflections A).card := by
  have hsplit : reflections A = A ∪ offReflections A := by
    ext r
    rw [mem_reflections, mem_union, mem_offReflections]
    constructor
    · rintro ⟨a, ha, b, hb, he⟩
      by_cases hab : a = b
      · have hr : r = a := by linarith
        exact Or.inl (hr.symm ▸ ha)
      · exact Or.inr ⟨a, ha, b, hb, hab, he⟩
    · rintro (hr | ⟨a, ha, b, hb, _, he⟩)
      · exact ⟨r, hr, r, hr, by ring⟩
      · exact ⟨a, ha, b, hb, he⟩
  have hd : Disjoint A (offReflections A) := by
    rw [disjoint_left]
    intro r hr hOff
    obtain ⟨a, ha, b, hb, hab, he⟩ := mem_offReflections.mp hOff
    exact hab (hf b hb a ha r hr (by linarith)).symm
  rw [hsplit, card_union_of_disjoint hd]

private def fiber (A : Finset ℚ) (r : ℚ) : Finset (ℚ × ℚ) :=
  A.offDiag.filter fun q => reflectPair q = r

private def survivingDeletions (A : Finset ℚ) (r : ℚ) : Finset ℚ :=
  A.filter fun z => r ∈ offReflections (A.erase z)

private theorem card_survivingDeletions_le {A : Finset ℚ} (hc : A.card = 6) {r : ℚ}
    (hr : r ∈ offReflections A) :
    (survivingDeletions A r).card ≤ 2 * (fiber A r).card + 2 := by
  obtain ⟨q, hq, hre⟩ := mem_image.mp hr
  have hqf : q ∈ fiber A r := mem_filter.mpr ⟨hq, hre⟩
  have hpos : 0 < (fiber A r).card := card_pos.mpr ⟨q, hqf⟩
  by_cases hone : (fiber A r).card = 1
  · obtain ⟨hqa, hqb, hqne⟩ := mem_offDiag.mp hq
    have hs : survivingDeletions A r ⊆ (A.erase q.1).erase q.2 := by
      intro z hz
      obtain ⟨hzA, hz'⟩ := mem_filter.mp hz
      obtain ⟨p, hp, hpr⟩ := mem_image.mp hz'
      have hp0 := mem_offDiag.mp hp
      have hpf : p ∈ fiber A r := mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨mem_of_mem_erase hp0.1, mem_of_mem_erase hp0.2.1, hp0.2.2⟩, hpr⟩
      have eq := card_le_one.mp hone.le p hpf q hqf
      subst p
      exact mem_erase.mpr ⟨(mem_erase.mp hp0.2.1).1.symm,
        mem_erase.mpr ⟨(mem_erase.mp hp0.1).1.symm, hzA⟩⟩
    have hle := card_le_card hs
    rw [card_erase_of_mem (mem_erase.mpr ⟨hqne.symm, hqb⟩), card_erase_of_mem hqa, hc] at hle
    omega
  · have hle := card_filter_le (s := A) (p := fun z => r ∈ offReflections (A.erase z))
    change (survivingDeletions A r).card ≤ A.card at hle
    omega

private theorem sum_survivingDeletions (A : Finset ℚ) :
    (∑ z ∈ A, (offReflections (A.erase z)).card) =
      ∑ r ∈ offReflections A, (survivingDeletions A r).card := by
  calc
    _ = ∑ z ∈ A, ∑ r ∈ offReflections A,
        if r ∈ offReflections (A.erase z) then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro z _
          exact card_eq_sum_ite (offReflections_mono (erase_subset z A))
    _ = ∑ r ∈ offReflections A, ∑ z ∈ A,
        if r ∈ offReflections (A.erase z) then (1 : ℕ) else 0 := sum_comm
    _ = _ := by simp only [sum_boole, Nat.cast_id, survivingDeletions]

/-- At most 26 reflections force a deletion with at most 21 reflections. -/
theorem exists_five_small {A : Finset ℚ} (hc : A.card = 6) (hf : ProgressionFree A)
    (h : (reflections A).card ≤ 26) : ∃ z ∈ A, (reflections (A.erase z)).card ≤ 21 := by
  have ho : (offReflections A).card ≤ 20 := by
    rw [card_reflections_eq_card_add_offReflections hf, hc] at h
    omega
  have htotal : (∑ r ∈ offReflections A, (fiber A r).card) = 30 := by
    unfold offReflections fiber
    rw [← card_eq_sum_card_image reflectPair A.offDiag, offDiag_card, hc]
  have hs : (∑ z ∈ A, (offReflections (A.erase z)).card) ≤ 100 := by
    rw [sum_survivingDeletions]
    calc
      _ ≤ ∑ r ∈ offReflections A, (2 * (fiber A r).card + 2) :=
        sum_le_sum (fun _ hr => card_survivingDeletions_le hc hr)
      _ = 2 * 30 + (offReflections A).card * 2 := by
        rw [sum_add_distrib, ← mul_sum, htotal]
        simp
      _ ≤ 100 := by omega
  by_contra! hn
  have hlarge : (∑ z ∈ A, (17 : ℕ)) ≤ ∑ z ∈ A, (offReflections (A.erase z)).card := by
    apply sum_le_sum
    intro z hz
    have hlarge' := hn z hz
    rw [card_reflections_eq_card_add_offReflections (progressionFree_mono (erase_subset _ _) hf),
      card_erase_of_mem hz, hc] at hlarge'
    omega
  rw [sum_const, hc] at hlarge
  simp at hlarge
  omega

/-- A subset with exactly one fewer point is obtained by deleting a point. -/
theorem exists_erase_eq_of_subset_card_succ {β : Type*} [DecidableEq β] {A B : Finset β}
    (hsub : B ⊆ A) (hc : A.card = B.card + 1) : ∃ z ∈ A, A.erase z = B := by
  have hdiff : (A \ B).card = 1 := by rw [card_sdiff_of_subset hsub, hc, Nat.add_sub_cancel_left]
  obtain ⟨z, hz⟩ := card_eq_one.mp hdiff
  have hmem : z ∈ A \ B := by rw [hz]; simp
  refine ⟨z, (mem_sdiff.mp hmem).1, ?_⟩
  ext w
  constructor
  · intro hw
    by_contra hn
    have hwd : w ∈ A \ B := mem_sdiff.mpr ⟨mem_of_mem_erase hw, hn⟩
    rw [hz, mem_singleton] at hwd
    exact (mem_erase.mp hw).1 hwd
  · intro hw
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hmem).2 (e ▸ hw), hsub hw⟩

/-- Affine equivalence is preserved under composition. -/
theorem affineShape_trans {A B C : Finset ℚ} (hAB : HasAffineShape A B)
    (hBC : HasAffineShape B C) : HasAffineShape A C := by
  obtain ⟨t, d, hd, hA⟩ := hAB
  obtain ⟨s, e, he, hB⟩ := hBC
  refine ⟨t + d * s, d * e, mul_ne_zero hd he, ?_⟩
  rw [hA, hB, image_image]
  congr 1
  funext z
  simp only [Function.comp_apply, affine]
  ring

/-- Normalize the one extra point by the same affine map as the five-point base. -/
theorem affineShape_insert {A B : Finset ℚ} {t d z : ℚ}
    (hd : d ≠ 0) (hA : A = insert z (B.image (affine t d))) :
    HasAffineShape A (insert ((z - t) / d) B) := by
  refine ⟨t, d, hd, ?_⟩
  rw [image_insert, hA]
  have he : affine t d ((z - t) / d) = z := by
    unfold affine
    field_simp
    ring
  rw [he]

end Reflection019
