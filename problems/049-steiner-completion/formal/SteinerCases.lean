import SteinerBridge

/-!
Two actual packings on the same seven labels. The checks inspect the
given blocks, their intersections and the possible third points at 01.
No list of candidate designs or candidate extra blocks is used.
-/

namespace SimpleLeave

open Finset

/-- A missing row cannot be filled if every one-point enlargement includes
some row already taken by an old block. -/
theorem blocked_row {α : Type*} [DecidableEq α] {V T : Finset α}
    {P : Family α} {t k : ℕ} (ht : t < k) (row : T ∈ V.powersetCard t)
    (miss : load P T = 0)
    (obstacle : ∀ x ∈ V, x ∉ T → ∃ U, U ⊆ insert x T ∧ U.card = t ∧ 0 < load P U) :
    ¬ ∃ D, Retains V t k P D := by
  rintro ⟨D, r⟩
  have n := Retains.balance r row
  obtain ⟨B, hB, hTB⟩ := load_pos.mp (show 0 < load (D \ P) T by omega)
  obtain ⟨hBV, hBk⟩ := mem_powersetCard.mp (r.2.1 (mem_sdiff.mp hB).1)
  have htT := (mem_powersetCard.mp row).2
  obtain ⟨x, hxB, hxT⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < B.card by omega)
  obtain ⟨U, hu, ut, used⟩ := obstacle x (hBV hxB) hxT
  have hUB : U ⊆ B := hu.trans (insert_subset_iff.mpr ⟨hxB, hTB⟩)
  have fresh : 0 < load (D \ P) U := load_pos.mpr ⟨B, hB, hUB⟩
  have cap := Retains.balance r (mem_powersetCard.mpr ⟨hUB.trans hBV, ut⟩)
  omega

/-- For the examples only, identify the extension by checking an explicit
candidate using its width, volume and intersection bounds. -/
theorem identify_fill {V : Finset ℕ} {P F : Family ℕ} {k : ℕ}
    (hk : 2 < k)
    (adm : ∀ i : ℕ, i < 2 → (k - i).choose (2 - i) ∣ (V.card - i).choose (2 - i))
    (sub : P ⊆ F) (valid : F ⊆ V.powersetCard k)
    (pairs : ∀ B ∈ F, ∀ R ∈ F, B ≠ R → (B ∩ R).card < 2)
    (volume : F.card * k.choose 2 = V.card.choose 2)
    (short : P.card + 1 = V.card.choose 2 / k.choose 2) :
    Retains V 2 k P F ∧ ∀ D, Retains V 2 k P D → D = F := by
  have pack := packing_by_overlap V pairs
  have noholes : uncovered V 2 F = ∅ := by
    apply card_eq_zero.mp
    rw [uncovered_size (m := 0) valid pack hk.le volume, Nat.zero_mul]
  have sol : Retains V 2 k P F := by
    refine ⟨sub, valid, ?_⟩
    intro T hT
    have cap := pack T hT
    have nz : load F T ≠ 0 := by
      intro h
      have mem : T ∈ uncovered V 2 F := mem_filter.mpr ⟨hT, h⟩
      rw [noholes] at mem
      exact notMem_empty _ mem
    omega
  have old : ∀ T ∈ V.powersetCard 2, load P T ≤ 1 := by
    intro T hT
    have small : P.filter (fun B => T ⊆ B) ⊆ F.filter (fun B => T ⊆ B) := by
      intro B hB
      obtain ⟨hb, hTB⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨sub hb, hTB⟩
    exact (card_le_card small).trans (pack T hT)
  have unq : ∃! D, Retains V 2 k P D :=
    (steiner_extension V 2 k 1 P hk (by decide) adm (sub.trans valid) old short).1
  obtain ⟨D, _, h⟩ := unq
  exact ⟨sol, fun B hb => (h B hb).trans (h F sol).symm⟩

namespace SevenLabels

def points := Finset.range 7
def common : Family ℕ := {{0, 3, 6}, {1, 4, 6}, {2, 5, 6}, {1, 3, 5}}
def six : Family ℕ := insert {0, 1, 2} (insert {2, 3, 4} common)
def seven : Family ℕ := insert {0, 4, 5} six
def five : Family ℕ := insert {0, 2, 4} common
def edge : Finset ℕ := {0, 1}

theorem admissible : ∀ i : ℕ, i < 2 →
    (3 - i).choose (2 - i) ∣ (points.card - i).choose (2 - i) := by
  intro i hi
  have split_i : i = 0 ∨ i = 1 := by omega
  rcases split_i with rfl | rfl <;> decide

private theorem triple_family {F : Family ℕ}
    (valid : ∀ B ∈ F, B ⊆ points ∧ B.card = 3) : F ⊆ points.powersetCard 3 :=
  fun B hB => mem_powersetCard.mpr (valid B hB)

/-- One short. The exact new block is 045, even with the labels fixed. -/
theorem one_short :
    Retains points 2 3 six seven ∧ seven \ six = {{0, 4, 5}} ∧
    ∀ D, Retains points 2 3 six D → D = seven := by
  have valid : seven ⊆ points.powersetCard 3 := triple_family (by decide)
  have pairs : ∀ B ∈ seven, ∀ R ∈ seven, B ≠ R → (B ∩ R).card < 2 := by decide
  have sub : six ⊆ seven := subset_insert _ _
  have h := identify_fill (k := 3) (by decide) admissible sub valid pairs (by decide) (by decide)
  have absent : ({0, 4, 5} : Finset ℕ) ∉ six := by decide
  exact ⟨h.1, insert_sdiff_cancel absent, h.2⟩

/-- Two short. The same order satisfies all divisors. Keeping 024 blocks
every possible way to repair the missing pair 01. -/
theorem two_short :
    five ⊆ points.powersetCard 3 ∧
    (∀ T ∈ points.powersetCard 2, load five T ≤ 1) ∧
    five.card + 2 = points.card.choose 2 / (3 : ℕ).choose 2 ∧
    ¬ ∃ D, Retains points 2 3 five D := by
  have valid : five ⊆ points.powersetCard 3 := triple_family (by decide)
  have pairs : ∀ B ∈ five, ∀ R ∈ five, B ≠ R → (B ∩ R).card < 2 := by decide
  refine ⟨valid, packing_by_overlap points pairs, by decide, ?_⟩
  have row : edge ∈ points.powersetCard 2 := mem_powersetCard.mpr (by decide)
  have miss : load five edge = 0 := by decide
  have witness : ∀ x ∈ points, x ∉ edge →
      0 < load five {0, x} ∨ 0 < load five {1, x} := by decide
  refine blocked_row (by decide : 2 < 3) row miss ?_
  intro x hx hn
  obtain ⟨u, hu, used⟩ : ∃ u ∈ edge, 0 < load five {u, x} := by
    rcases witness x hx hn with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  have ne : u ≠ x := fun eq => hn (eq ▸ hu)
  have sub : ({u, x} : Finset ℕ) ⊆ insert x edge :=
    insert_subset_iff.mpr ⟨mem_insert_of_mem hu, singleton_subset_iff.mpr (mem_insert_self x edge)⟩
  exact ⟨{u, x}, sub, card_pair_eq_two_iff.mpr ne, used⟩

def quads : Family ℕ := {{0, 1, 2, 3}, {0, 4, 5, 6}}

/-- With four-point blocks, passing the point test and being one short
of the rounded-down volume still do not replace the test at rank zero. -/
theorem floor_failure :
    quads ⊆ points.powersetCard 4 ∧
    (∀ T ∈ points.powersetCard 2, load quads T ≤ 1) ∧
    quads.card + 1 = points.card.choose 2 / (4 : ℕ).choose 2 ∧
    (4 - 1 : ℕ).choose (2 - 1) ∣ (points.card - 1).choose (2 - 1) ∧
    ¬ ∃ D, Retains points 2 4 quads D := by
  have valid : ∀ B ∈ quads, B ⊆ points ∧ B.card = 4 := by decide
  have meet : ∀ B ∈ quads, ∀ R ∈ quads, B ≠ R → (B ∩ R).card < 2 := by decide
  refine ⟨fun B hB => mem_powersetCard.mpr (valid B hB),
    packing_by_overlap points meet, by decide, by decide, ?_⟩
  rintro ⟨D, hD⟩
  have vol := Retains.volume hD (by decide)
  rw [show (4 : ℕ).choose 2 = 6 by decide, show points.card.choose 2 = 21 by decide] at vol
  omega

end SevenLabels

namespace FourLabels

def points := Finset.range 4
def old : Family ℕ := {{0, 1, 2}}

/-- Now volume is exact, but at the unused point 3 an exact design would
have to partition three incident pairs into groups of two. -/
theorem point_failure :
    old ⊆ points.powersetCard 3 ∧
    (∀ T ∈ points.powersetCard 2, load old T ≤ 1) ∧
    (old.card + 1) * (3 : ℕ).choose 2 = points.card.choose 2 ∧
    ¬ ∃ D, Retains points 2 3 old D := by
  have valid : ∀ B ∈ old, B ⊆ points ∧ B.card = 3 := by decide
  have meet : ∀ B ∈ old, ∀ R ∈ old, B ≠ R → (B ∩ R).card < 2 := by decide
  refine ⟨fun B hB => mem_powersetCard.mpr (valid B hB),
    packing_by_overlap points meet, by decide, ?_⟩
  rintro ⟨D, r⟩
  have hi : ({3} : Finset ℕ) ⊆ points := by decide
  have eq := Retains.link_count r (by decide) hi (by decide)
  rw [card_singleton, show (3 - 1 : ℕ).choose (2 - 1) = 2 by decide,
      show (points.card - 1).choose (2 - 1) = 3 by decide] at eq
  omega

end FourLabels

end SimpleLeave
