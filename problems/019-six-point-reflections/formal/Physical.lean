import Numeric
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Finset

namespace Prime019

variable {p : ℕ}

def pointSet (p : ℕ) (xs : List ℕ) : Finset (ZMod p) :=
  (xs.map (fun x : ℕ => (x : ZMod p))).toFinset

def reflections (A : Finset (ZMod p)) : Finset (ZMod p) :=
  (A ×ˢ A).image fun q => 2 * q.1 - q.2

def ProgressionFree (A : Finset (ZMod p)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b

theorem mem_pointSet {xs : List ℕ} {z : ZMod p} :
    z ∈ pointSet p xs ↔ ∃ i ∈ xs, (i : ZMod p) = z := by
  simp [pointSet]

theorem mem_reflections {A : Finset (ZMod p)} {z : ZMod p} :
    z ∈ reflections A ↔ ∃ a ∈ A, ∃ b ∈ A, 2 * a - b = z := by
  simp only [reflections, mem_image, mem_product, Prod.exists]
  tauto

theorem cast_residue {a b : ℕ} (hb : b < p) :
    (residue p a b : ZMod p) = 2 * (a : ZMod p) - (b : ZMod p) := by
  have h : b ≤ 2 * a + p := by omega
  simp [residue, ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add, Nat.cast_mul]

theorem cast_inj_of_lt {a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg ZMod.val h

theorem count_reflections [NeZero p] {xs : List ℕ} (hbound : ∀ x ∈ xs, x < p) :
    (reflections (pointSet p xs)).card = valueCount p xs := by
  have hs : ((values p xs).toFinset.image (fun n : ℕ => (n : ZMod p))) =
      reflections (pointSet p xs) := by
    ext z
    simp only [mem_image, List.mem_toFinset, values, List.mem_flatMap, List.mem_map,
      mem_reflections, mem_pointSet]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, he⟩
      exact ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, (cast_residue (hbound b hb)).symm.trans he⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, he⟩
      exact ⟨residue p a b, ⟨a, ha, b, hb, rfl⟩, (cast_residue (hbound b hb)).trans he⟩
  have hsmall (n : ℕ) (hn : n ∈ (values p xs).toFinset) : n < p := by
    simp only [List.mem_toFinset, values, List.mem_flatMap, List.mem_map] at hn
    obtain ⟨a, _, b, _, rfl⟩ := hn
    exact Nat.mod_lt _ (NeZero.pos p)
  rw [← hs, card_image_of_injOn]
  · rfl
  · intro a ha b hb h
    exact cast_inj_of_lt (hsmall a ha) (hsmall b hb) h

theorem not_badAP {xs : List ℕ} (hbound : ∀ x ∈ xs, x < p)
    (hf : ProgressionFree (pointSet p xs)) : badAP p xs = false := by
  cases hb : badAP p xs with
  | false => rfl
  | true =>
    simp only [badAP, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
      List.contains_iff_mem] at hb
    obtain ⟨a, ha, b, hb, hne, hres⟩ := hb
    have he : (b : ZMod p) + (residue p a b : ZMod p) = 2 * (a : ZMod p) := by
      rw [cast_residue (hbound b hb)]
      ring
    have hba := hf _ (mem_pointSet.mpr ⟨b, hb, rfl⟩)
      _ (mem_pointSet.mpr ⟨a, ha, rfl⟩) _ (mem_pointSet.mpr ⟨_, hres, rfl⟩) he
    exact (hne (cast_inj_of_lt (hbound b hb) (hbound a ha) hba).symm).elim

section Prime

variable [Fact p.Prime]

def affine (t d z : ZMod p) : ZMod p := t + d * z

theorem affine_inj (t : ZMod p) {d : ZMod p} (hd : d ≠ 0) :
    Function.Injective (affine t d) := by
  intro x y h
  exact mul_left_cancel₀ hd (add_left_cancel h)

theorem affine_reflection (t d a b : ZMod p) :
    2 * affine t d a - affine t d b = affine t d (2 * a - b) := by
  unfold affine
  ring

theorem reflections_image (A : Finset (ZMod p)) (t d : ZMod p) :
    reflections (A.image (affine t d)) = (reflections A).image (affine t d) := by
  ext z
  simp only [mem_reflections, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
    exact ⟨2 * a - b, ⟨a, ha, b, hb, rfl⟩, (affine_reflection t d a b).symm.trans h⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, affine_reflection t d a b⟩

theorem free_image {A : Finset (ZMod p)} {t d : ZMod p} (hd : d ≠ 0)
    (hf : ProgressionFree A) : ProgressionFree (A.image (affine t d)) := by
  intro a ha b hb c hc he
  obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
  have hh : affine t d (2 * b' - c') = affine t d a' := by
    rw [← affine_reflection]
    linear_combination -he
  have h' := affine_inj t hd hh
  exact congrArg _ (hf _ ha' _ hb' _ hc' (by linear_combination -h'))

def HasAffineShape (A B : Finset (ZMod p)) : Prop :=
  ∃ t d : ZMod p, d ≠ 0 ∧ A = B.image (affine t d)

theorem affine_comp (t d s e : ZMod p) :
    affine t d ∘ affine s e = affine (t + d*s) (d*e) := by
  funext x
  simp only [Function.comp_apply, affine]
  ring

theorem shape_trans {A B C : Finset (ZMod p)} (hAB : HasAffineShape A B)
    (hBC : HasAffineShape B C) : HasAffineShape A C := by
  obtain ⟨t, d, hd, hA⟩ := hAB
  obtain ⟨s, e, he, hB⟩ := hBC
  refine ⟨t+d*s, d*e, mul_ne_zero hd he, ?_⟩
  rw [hA, hB, image_image, affine_comp]

theorem shape_symm {A B : Finset (ZMod p)} (h : HasAffineShape A B) : HasAffineShape B A := by
  obtain ⟨t, d, hd, hA⟩ := h
  refine ⟨-(d⁻¹*t), d⁻¹, inv_ne_zero hd, ?_⟩
  rw [hA, image_image, affine_comp]
  simp only [neg_add_cancel, inv_mul_cancel₀ hd]
  have he : affine (0 : ZMod p) 1 = id := by funext z; simp [affine]
  rw [he, image_id]

theorem normalize {A : Finset (ZMod p)} (hc : A.card = 6) (hf : ProgressionFree A) :
    ∃ B : Finset (ZMod p), B.card = 6 ∧ 0 ∈ B ∧ 1 ∈ B ∧ ProgressionFree B ∧
      (reflections B).card = (reflections A).card ∧ HasAffineShape A B := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < A.card)
  let d := (b-a)⁻¹
  have hd : d ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hab.symm)
  let t := -(d*a)
  let B := A.image (affine t d)
  refine ⟨B, ?_, ?_, ?_, free_image hd hf, ?_, shape_symm ⟨t,d,hd,rfl⟩⟩
  · rwa [card_image_of_injective _ (affine_inj t hd)]
  · exact mem_image.mpr ⟨a, ha, by simp [t, affine]⟩
  · apply mem_image.mpr
    refine ⟨b, hb, ?_⟩
    have h : d * (b-a) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm)
    dsimp [affine, t]
    linear_combination h
  · change (reflections (A.image (affine t d))).card = _
    rw [reflections_image, card_image_of_injective _ (affine_inj t hd)]

theorem ordered_tail {B : Finset (ZMod p)} (hc : B.card = 6) (hzero : 0 ∈ B)
    (hone : 1 ∈ B) : ∃ ys ∈ tails p 4 2, pointSet p (0 :: 1 :: ys) = B ∧
      ∀ x ∈ (0 :: 1 :: ys : List ℕ), x < p := by
  let S := (B.erase 0).erase 1
  let T := S.image ZMod.val
  let ys := T.sort (· ≤ ·)
  have hS : S.card = 4 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨one_ne_zero, hone⟩), card_erase_of_mem hzero, hc]
  have hys : ys.toFinset = T := sort_toFinset _ _
  have hlen : ys.length = 4 := by
    rw [length_sort, card_image_of_injective _ (ZMod.val_injective p), hS]
  have hmono : ys.Pairwise (· < ·) := by
    have hle := T.pairwise_sort (· ≤ ·)
    have hne : ys.Pairwise (· ≠ ·) := T.sort_nodup (· ≤ ·)
    exact (hle.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have sb (x : ℕ) (hx : x ∈ ys) : 2 ≤ x ∧ x < p := by
    have hxt : x ∈ T := hys ▸ List.mem_toFinset.mpr hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hxt
    have hlt := z.val_lt
    have hn1 := (mem_erase.mp hz).1
    have hn0 := (mem_erase.mp (mem_erase.mp hz).2).1
    have h0 : z.val ≠ 0 := fun h => hn0 (by simpa [h] using (ZMod.natCast_zmod_val z).symm)
    have h1 : z.val ≠ 1 := fun h => hn1 (by simpa [h] using (ZMod.natCast_zmod_val z).symm)
    exact ⟨by omega,hlt⟩
  have hmem := mem_tails ys 2 hmono sb
  rw [hlen] at hmem
  have hp := (Fact.out : p.Prime).two_le
  refine ⟨ys, hmem, ?_, ?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := mem_pointSet.mp hz
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · simpa using hzero
      · simpa using hone
      · have ht : a ∈ T := hys ▸ List.mem_toFinset.mpr ha
        obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
        rw [ZMod.natCast_zmod_val]
        exact mem_of_mem_erase (mem_of_mem_erase hu)
    · intro hz
      by_cases h0 : z = 0
      · exact mem_pointSet.mpr ⟨0, by simp, by simp [h0]⟩
      by_cases h1 : z = 1
      · exact mem_pointSet.mpr ⟨1, by simp, by simp [h1]⟩
      have hS' : z ∈ S := mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, hz⟩⟩
      have hT' : z.val ∈ T := mem_image_of_mem _ hS'
      have hs' : z.val ∈ ys := List.mem_toFinset.mp (hys.symm ▸ hT')
      exact mem_pointSet.mpr ⟨z.val, by simp [hs'], ZMod.natCast_zmod_val _⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · exact (sb x hx).2

end Prime

end Prime019
