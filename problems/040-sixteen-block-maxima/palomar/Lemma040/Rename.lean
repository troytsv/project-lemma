module

public import Init

@[expose] public section

namespace Cov

/-- A single permutation on all labels carries the row sets in both directions. -/
def Renamed (A B : List Nat) : Prop :=
  ∃ f : Nat → Nat,
    (∀ i, i < 16 → f i < 16) ∧
    (∀ i j, i < 16 → j < 16 → f i = f j → i = j) ∧
    (∀ j, j < 16 → ∃ i, i < 16 ∧ f i = j) ∧
    (∀ x ∈ A, ∃ y ∈ B, ∀ i, i < 16 → x.testBit i = y.testBit (f i)) ∧
    (∀ y ∈ B, ∃ x ∈ A, ∀ i, i < 16 → x.testBit i = y.testBit (f i))

namespace Rename

/-- Nibble i is the destination of bit i, starting at the low end. -/
def slot (p i : Nat) : Nat := (p >>> (4*i)) &&& 15

def mark (p x i : Nat) : Nat :=
  if x.testBit i then 2 ^ slot p i else 0

def imageOn (p x : Nat) (indices : List Nat) : Nat :=
  indices.foldr (fun i rest => mark p x i ||| rest) 0

def image (p x : Nat) : Nat := imageOn p x (List.range 16)

theorem imageOn_hit (p x j : Nat) (indices : List Nat) :
    (imageOn p x indices).testBit j = true ↔
      ∃ i ∈ indices, x.testBit i = true ∧ slot p i = j := by
  induction indices with
  | nil =>
    change Nat.testBit 0 j = true ↔ _
    simp
  | cons a tail ih =>
    change (mark p x a ||| imageOn p x tail).testBit j = true ↔ _
    have one : (mark p x a).testBit j = true ↔ x.testBit a = true ∧ slot p a = j := by
      cases hx : x.testBit a <;> simp [mark, hx, Nat.testBit_two_pow]
    rw [Nat.testBit_or, Bool.or_eq_true_iff, one, ih]
    constructor
    · rintro (ha | ⟨i, hi, hi'⟩)
      · exact ⟨a, List.mem_cons.mpr (.inl rfl), ha⟩
      · exact ⟨i, List.mem_cons.mpr (.inr hi), hi'⟩
    · rintro ⟨i, hi, hi'⟩
      rcases List.mem_cons.mp hi with e | he
      · subst i
        exact .inl hi'
      · exact .inr ⟨i, he, hi'⟩

theorem image_hit (p x j : Nat) :
    (image p x).testBit j = true ↔
      ∃ i, i < 16 ∧ x.testBit i = true ∧ slot p i = j := by
  simp only [image, imageOn_hit, List.mem_range]

theorem onto {p : Nat} (h : image p (2^16 - 1) = 2^16 - 1) :
    ∀ j, j < 16 → ∃ i, i < 16 ∧ slot p i = j := by
  intro j hj
  have hit : (image p (2^16 - 1)).testBit j = true := by
    rw [h, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  obtain ⟨i, hi, _, e⟩ := (image_hit _ _ _).mp hit
  exact ⟨i, hi, e⟩

/-- A collision would leave a surjection even after erasing one of the two inputs. -/
theorem unique {p : Nat} (sur : ∀ j, j < 16 → ∃ i, i < 16 ∧ slot p i = j) :
    ∀ i j, i < 16 → j < 16 → slot p i = slot p j → i = j := by
  intro i j hi hj e
  apply Decidable.byContradiction
  intro hne
  have sub : List.range 16 ⊆ ((List.range 16).erase j).map (slot p) := by
    intro k hk
    obtain ⟨a, ha, he⟩ := sur k (List.mem_range.mp hk)
    apply List.mem_map.mpr
    by_cases haj : a = j
    · subst a
      exact ⟨i, (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr hi), e.trans he⟩
    · exact ⟨a, (List.mem_erase_of_ne haj).mpr (List.mem_range.mpr ha), he⟩
  have tooFew := List.nodup_range.length_le_of_subset sub
  rw [List.length_map, List.length_erase_of_mem (List.mem_range.mpr hj),
      List.length_range] at tooFew
  exact (by decide : ¬ (16 ≤ 16 - 1)) tooFew

theorem image_bits {p : Nat}
    (inj : ∀ i j, i < 16 → j < 16 → slot p i = slot p j → i = j)
    (x i : Nat) (hi : i < 16) :
    x.testBit i = (image p x).testBit (slot p i) := by
  apply Bool.eq_iff_iff.mpr
  rw [image_hit]
  constructor
  · exact fun hx => ⟨i, hi, hx, rfl⟩
  · rintro ⟨a, ha, hx, he⟩
    rw [← inj a i ha hi he]
    exact hx

end Rename

/-- The full-mask test checks the permutation just once, including unused labels. -/
def renameOK (p : Nat) (A B : List Nat) : Bool :=
  let C := A.map (Rename.image p)
  (Rename.image p (2^16 - 1) == 2^16 - 1) && (C.all B.contains && B.all C.contains)

theorem rename_sound {p : Nat} {A B : List Nat} (h : renameOK p A B = true) :
    Renamed A B := by
  let C := A.map (Rename.image p)
  change ((Rename.image p (2^16 - 1) == 2^16 - 1) &&
    (C.all B.contains && B.all C.contains)) = true at h
  obtain ⟨hp, hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hAB, hBA⟩ := Bool.and_eq_true_iff.mp hh
  have sur := Rename.onto (eq_of_beq hp)
  have inj := Rename.unique sur
  refine ⟨Rename.slot p, ?_, inj, sur, ?_, ?_⟩
  · intro i _
    exact Nat.and_lt_two_pow (p >>> (4*i)) (n := 4) (by decide : 15 < 2^4)
  · intro x hx
    have hx' : Rename.image p x ∈ C := List.mem_map.mpr ⟨x, hx, rfl⟩
    exact ⟨_, List.contains_iff_mem.mp (List.all_eq_true.mp hAB _ hx'),
      Rename.image_bits inj x⟩
  · intro y hy
    have hy' : y ∈ C := List.contains_iff_mem.mp (List.all_eq_true.mp hBA _ hy)
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hy'
    subst y
    exact ⟨x, hx, Rename.image_bits inj x⟩

end Cov
