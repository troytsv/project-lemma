module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Reflection019

variable {α : Type*} [CommRing α] [LinearOrder α]

/-- The full reflection set, including the pairs with equal arguments. -/
def reflections (A : Finset α) : Finset α :=
  (A ×ˢ A).image fun q => 2 * q.1 - q.2

def ProgressionFree (A : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b

def pointSet (x : Fin 6 → α) : Finset α :=
  univ.image x

def offValues (x : Fin 6 → α) : Finset α :=
  univ.offDiag.image fun q : Fin 6 × Fin 6 => 2 * x q.1 - x q.2

def OrderedFree (x : Fin 6 → α) : Prop :=
  StrictMono x ∧ ∀ i j k : Fin 6, i < j → j < k → x i + x k ≠ 2 * x j

theorem mem_reflections {A : Finset α} {z : α} :
    z ∈ reflections A ↔ ∃ a ∈ A, ∃ b ∈ A, 2 * a - b = z := by
  simp only [reflections, mem_image, mem_product, Prod.exists]
  tauto

omit [CommRing α] in
theorem mem_pointSet {x : Fin 6 → α} {z : α} :
    z ∈ pointSet x ↔ ∃ i, x i = z := by
  simp [pointSet]

theorem mem_offValues {x : Fin 6 → α} {z : α} :
    z ∈ offValues x ↔ ∃ i j, i ≠ j ∧ 2 * x i - x j = z := by
  simp [offValues, Prod.exists]

omit [CommRing α] in
theorem pointSet_card {x : Fin 6 → α} (hx : Function.Injective x) :
    (pointSet x).card = 6 := by
  simp [pointSet, card_image_of_injective _ hx]

variable [IsStrictOrderedRing α]

theorem orderedFree_iff {x : Fin 6 → α} (hx : StrictMono x) :
    OrderedFree x ↔ ProgressionFree (pointSet x) := by
  constructor
  · intro hf a ha b hb c hc he
    obtain ⟨i, rfl⟩ := mem_pointSet.mp ha
    obtain ⟨j, rfl⟩ := mem_pointSet.mp hb
    obtain ⟨k, rfl⟩ := mem_pointSet.mp hc
    rcases lt_trichotomy i k with hik | rfl | hki
    · have hij : i < j := hx.lt_iff_lt.mp (by linarith [hx hik])
      have hjk : j < k := hx.lt_iff_lt.mp (by linarith [hx hik])
      exact (hf.2 i j k hij hjk he).elim
    · linarith
    · have hkj : k < j := hx.lt_iff_lt.mp (by linarith [hx hki])
      have hji : j < i := hx.lt_iff_lt.mp (by linarith [hx hki])
      exact (hf.2 k j i hkj hji (by linarith)).elim
  · intro hf
    refine ⟨hx, fun i j k hij _ he => (hx hij).ne ?_⟩
    exact hf (x i) (mem_pointSet.mpr ⟨i, rfl⟩) (x j) (mem_pointSet.mpr ⟨j, rfl⟩)
      (x k) (mem_pointSet.mpr ⟨k, rfl⟩) he

theorem exists_ordered_of_card {A : Finset α} (hcard : A.card = 6)
    (hf : ProgressionFree A) : ∃ x : Fin 6 → α, pointSet x = A ∧ OrderedFree x := by
  let e := A.orderEmbOfFin hcard
  have hset : pointSet e = A := by
    ext z
    rw [mem_pointSet]
    change z ∈ Set.range e ↔ z ∈ A
    rw [A.range_orderEmbOfFin hcard]
    rfl
  refine ⟨e, hset, (orderedFree_iff e.strictMono).mpr ?_⟩
  rwa [hset]

theorem reflections_pointSet (x : Fin 6 → α) :
    reflections (pointSet x) = pointSet x ∪ offValues x := by
  ext z
  simp only [mem_reflections, mem_union, mem_pointSet, mem_offValues]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, h⟩
    by_cases hij : i = j
    · subst j
      exact Or.inl ⟨i, by linarith⟩
    · exact Or.inr ⟨i, j, hij, h⟩
  · rintro (⟨i, rfl⟩ | ⟨i, j, _, h⟩)
    · exact ⟨x i, ⟨i, rfl⟩, x i, ⟨i, rfl⟩, by ring⟩
    · exact ⟨x i, ⟨i, rfl⟩, x j, ⟨j, rfl⟩, h⟩

theorem card_reflections_pointSet_of_injective {x : Fin 6 → α} (hx : Function.Injective x)
    (hfree : ProgressionFree (pointSet x)) :
    (reflections (pointSet x)).card = 6 + (offValues x).card := by
  have hd : Disjoint (pointSet x) (offValues x) := by
    rw [disjoint_left]
    intro z hz ho
    obtain ⟨i, j, hij, he⟩ := mem_offValues.mp ho
    have h := hfree (x j) (mem_pointSet.mpr ⟨j, rfl⟩) (x i) (mem_pointSet.mpr ⟨i, rfl⟩)
      z hz (by linarith)
    exact hij (hx h).symm
  rw [reflections_pointSet, card_union_of_disjoint hd, pointSet_card hx]

theorem card_reflections_pointSet {x : Fin 6 → α} (hx : OrderedFree x) :
    (reflections (pointSet x)).card = 6 + (offValues x).card :=
  card_reflections_pointSet_of_injective hx.1.injective ((orderedFree_iff hx.1).mp hx)

/-- Distinct representatives give a cardinality lower bound. -/
theorem card_ge_of_representatives {β : Type*} [DecidableEq β] {n : ℕ}
    {S : Finset β} {f : Fin n → β}
    (hmem : ∀ i, f i ∈ S) (hsep : ∀ i j, i < j → f i ≠ f j) : n ≤ S.card := by
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hsep i j hij he).elim
    · exact hij
    · exact (hsep j i hji he.symm).elim
  simpa using card_le_card_of_injOn (s := univ) (t := S) f (fun i _ => hmem i)
    (fun _ _ _ _ he => hinj he)

/-- An integer affine change of coordinates. The multiplier may be negative. -/
def affine (t d z : α) : α := t + d * z

theorem affine_injective (t : α) {d : α} (hd : d ≠ 0) :
    Function.Injective (affine t d) := by
  intro x y h
  exact mul_left_cancel₀ hd (add_left_cancel h)

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem affine_reflection (t d a b : α) :
    2 * affine t d a - affine t d b = affine t d (2 * a - b) := by
  unfold affine
  ring

omit [IsStrictOrderedRing α] in
theorem reflections_image_affine (A : Finset α) (t d : α) :
    reflections (A.image (affine t d)) = (reflections A).image (affine t d) := by
  ext z
  simp only [mem_reflections, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
    exact ⟨2 * a - b, ⟨a, ha, b, hb, rfl⟩, (affine_reflection t d a b).symm.trans h⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, affine_reflection t d a b⟩

theorem progressionFree_image_affine_iff (A : Finset α) (t : α) {d : α} (hd : d ≠ 0) :
    ProgressionFree (A.image (affine t d)) ↔ ProgressionFree A := by
  constructor
  · intro hf a ha b hb c hc he
    apply affine_injective t hd
    apply hf _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ hc)
    have e : 2 * b - c = a := by linarith
    have h := affine_reflection t d b c
    rw [e] at h
    linarith
  · intro hf a ha b hb c hc he
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    apply congrArg (affine t d)
    apply hf a' ha' b' hb' c' hc'
    have e : affine t d (2 * b' - c') = affine t d a' := by
      rw [← affine_reflection]
      linarith
    have e' := affine_injective t hd e
    linarith

theorem card_reflections_image_affine (A : Finset α) (t : α) {d : α} (hd : d ≠ 0) :
    (reflections (A.image (affine t d))).card = (reflections A).card := by
  rw [reflections_image_affine, card_image_of_injective _ (affine_injective t hd)]

/-- The same points viewed as rationals. -/
def asRational (A : Finset ℤ) : Finset ℚ :=
  A.image fun z : ℤ => (z : ℚ)

theorem asRational_injective : Function.Injective asRational := by
  intro A B he
  ext z
  have key (S : Finset ℤ) : (z : ℚ) ∈ asRational S ↔ z ∈ S := by
    simp [asRational, mem_image, Int.cast_injective.eq_iff]
  rw [← key, he, key]

@[simp] theorem card_asRational (A : Finset ℤ) : (asRational A).card = A.card :=
  card_image_of_injective _ Int.cast_injective

@[simp] theorem pointSet_cast_rat (x : Fin 6 → ℤ) :
    pointSet (fun i => (x i : ℚ)) = asRational (pointSet x) := by
  simp [pointSet, asRational, image_image, Function.comp_def]

@[simp] theorem offValues_cast_rat (x : Fin 6 → ℤ) :
    offValues (fun i => (x i : ℚ)) = asRational (offValues x) := by
  simp [offValues, asRational, image_image, Function.comp_def, Int.cast_sub, Int.cast_mul]

theorem reflections_cast_rat (A : Finset ℤ) :
    reflections (asRational A) = asRational (reflections A) := by
  ext z
  simp only [asRational, mem_reflections, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
    exact ⟨2 * a - b, ⟨a, ha, b, hb, rfl⟩, by simpa using h⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by simp⟩

@[simp] theorem card_reflections_cast_rat (A : Finset ℤ) :
    (reflections (asRational A)).card = (reflections A).card := by
  rw [reflections_cast_rat, card_asRational]

@[simp] theorem progressionFree_cast_rat (A : Finset ℤ) :
    ProgressionFree (asRational A) ↔ ProgressionFree A := by
  constructor
  · intro hf a ha b hb c hc he
    exact_mod_cast (hf (a : ℚ) (mem_image_of_mem _ ha) (b : ℚ) (mem_image_of_mem _ hb)
      (c : ℚ) (mem_image_of_mem _ hc) (by exact_mod_cast he))
  · intro hf a ha b hb c hc he
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    exact_mod_cast (hf a' ha' b' hb' c' hc' (by exact_mod_cast he))

/-- Membership in this family permits translation and either sign of the scale. -/
def HasAffineShape (A B : Finset α) : Prop :=
  ∃ t d : α, d ≠ 0 ∧ A = B.image (affine t d)

/-- A shape containing zero and two consecutive integers needs no rational affine parameters. -/
theorem affineShape_cast_rat_iff {A B : Finset ℤ} (hzero : 0 ∈ B)
    (hunit : ∃ u : ℤ, u ∈ B ∧ u + 1 ∈ B) :
    HasAffineShape (asRational A) (asRational B) ↔ HasAffineShape A B := by
  have cast_image (t d : ℤ) :
      asRational (B.image (affine t d)) =
        (asRational B).image (affine (t : ℚ) (d : ℚ)) := by
    simp [asRational, image_image, Function.comp_def, affine, Int.cast_add, Int.cast_mul]
  constructor
  · rintro ⟨t, d, hd, he⟩
    obtain ⟨u, hu, hv⟩ := hunit
    have image_mem (z : ℤ) (hz : z ∈ B) : ∃ w ∈ A, (w : ℚ) = affine t d z := by
      have hmem : affine t d (z : ℚ) ∈ asRational A := he ▸ mem_image_of_mem _
        (mem_image_of_mem (fun n : ℤ => (n : ℚ)) hz)
      exact mem_image.mp hmem
    obtain ⟨s, _, hs⟩ := image_mem 0 hzero
    obtain ⟨a, _, ha⟩ := image_mem u hu
    obtain ⟨b, _, hb⟩ := image_mem (u + 1) hv
    have ht : (s : ℚ) = t := by simpa [affine] using hs
    have hd' : ((b - a : ℤ) : ℚ) = d := by
      rw [Int.cast_sub, ha, hb, Int.cast_add, Int.cast_one]
      unfold affine
      ring
    refine ⟨s, b - a, ?_, ?_⟩
    · intro h
      exact hd (hd'.symm.trans (by simp [h]))
    · apply asRational_injective
      rw [cast_image, ht, hd']
      exact he
  · rintro ⟨t, d, hd, rfl⟩
    exact ⟨t, d, by exact_mod_cast hd, cast_image t d⟩

/-- The four primitive representatives, with polarity absorbed by the affine multiplier. -/
def extremalShape (i : Fin 4) : Finset ℤ :=
  (![({0, 1, 3, 7, 9, 12} : Finset ℤ), {0, 1, 4, 6, 9, 10}, {0, 2, 3, 7, 8, 10},
    {0, 2, 5, 6, 9, 11}] : Fin 4 → Finset ℤ) i

theorem extremalShape_zero (i : Fin 4) : 0 ∈ extremalShape i := by
  fin_cases i <;> decide

theorem extremalShape_unit (i : Fin 4) : ∃ u : ℤ, u ∈ extremalShape i ∧ u + 1 ∈ extremalShape i := by
  fin_cases i
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩

theorem extremalShape_cast_rat_iff (A : Finset ℤ) (i : Fin 4) :
    HasAffineShape (asRational A) (asRational (extremalShape i)) ↔
      HasAffineShape A (extremalShape i) :=
  affineShape_cast_rat_iff (extremalShape_zero i) (extremalShape_unit i)

theorem extremalShape_spec (i : Fin 4) :
    (extremalShape i).card = 6 ∧ ProgressionFree (extremalShape i) ∧
      (reflections (extremalShape i)).card = 26 := by
  fin_cases i <;> (unfold ProgressionFree; decide +kernel)

theorem hasAffineShape_extremal_spec {A : Finset ℤ} {i : Fin 4}
    (h : HasAffineShape A (extremalShape i)) :
    A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 26 := by
  obtain ⟨t, d, hd, rfl⟩ := h
  obtain ⟨hcard, hfree, href⟩ := extremalShape_spec i
  rw [card_image_of_injective _ (affine_injective t hd), progressionFree_image_affine_iff _ _ hd,
    card_reflections_image_affine _ _ hd]
  exact ⟨hcard, hfree, href⟩

/-- A rational bound for arbitrary ordered six-tuples gives the integer set bound. -/
theorem integer_lower_from_rational {m : ℕ}
    (hr : ∀ x : Fin 6 → ℚ, OrderedFree x → m ≤ 6 + (offValues x).card)
    {A : Finset ℤ} (hcard : A.card = 6) (hf : ProgressionFree A) :
    m ≤ (reflections A).card := by
  obtain ⟨x, hset, hx⟩ := exists_ordered_of_card ((card_asRational A).trans hcard)
    ((progressionFree_cast_rat A).mpr hf)
  have h := hr x hx
  rwa [← card_reflections_pointSet hx, hset, card_reflections_cast_rat] at h

/-- A rational equality classification for ordered six-tuples descends to integer sets. -/
theorem integer_classification_from_rational
    (hr : ∀ x : Fin 6 → ℚ, OrderedFree x → (offValues x).card = 20 →
      ∃ i : Fin 4, HasAffineShape (pointSet x) (asRational (extremalShape i)))
    {A : Finset ℤ} (hcard : A.card = 6) (hf : ProgressionFree A) :
    (reflections A).card = 26 ↔ ∃ i : Fin 4, HasAffineShape A (extremalShape i) := by
  constructor
  · intro he
    obtain ⟨x, hset, hx⟩ := exists_ordered_of_card ((card_asRational A).trans hcard)
      ((progressionFree_cast_rat A).mpr hf)
    have c := card_reflections_pointSet hx
    rw [hset, card_reflections_cast_rat, he] at c
    obtain ⟨i, hi⟩ := hr x hx (by omega)
    rw [hset] at hi
    exact ⟨i, (extremalShape_cast_rat_iff A i).mp hi⟩
  · rintro ⟨i, hi⟩
    exact (hasAffineShape_extremal_spec hi).2.2

end Reflection019
