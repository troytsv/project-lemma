module

public import Lemma040.Route
public import Lemma040.ALColumnPhysical

@[expose] public section

namespace Heavy
open Finset

theorem move_testBit (p : List Nat) (x j : Nat) :
    (move p x).testBit j = true ↔
      ∃ i < p.length, x.testBit i = true ∧ p[i]?.getD 16 = j := by
  induction p generalizing x with
  | nil => simp [move]
  | cons a p ih =>
    have bit : (if x.testBit 0 then 2^a else 0 : Nat).testBit j = true ↔
        x.testBit 0 = true ∧ a = j := by
      cases x.testBit 0
      · simp
      · simp [Nat.testBit_two_pow]
    rw [move, Nat.testBit_or, Bool.or_eq_true, bit, ih, List.length_cons]
    constructor
    · rintro (⟨hx,hj⟩ | ⟨i,hi,hx,hj⟩)
      · exact ⟨0, Nat.zero_lt_succ _, hx, hj⟩
      · rw [Nat.testBit_shiftRight, Nat.add_comm 1 i] at hx
        exact ⟨i+1, Nat.succ_lt_succ hi, hx, hj⟩
    · rintro ⟨i,hi,hx,hj⟩
      cases i with
      | zero => exact Or.inl ⟨hx,hj⟩
      | succ i =>
        refine Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, ?_, hj⟩
        rw [Nat.testBit_shiftRight, Nat.add_comm 1 i]
        exact hx

theorem validPerm_fields {p : List Nat} (hp : validPerm p = true) :
    (p.length = 16 ∧ ∀ a ∈ p, a < 16) ∧ move p 65535 = 65535 := by
  simp only [validPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hp
  exact hp

theorem validPerm_length {p : List Nat} (hp : validPerm p = true) : p.length = 16 :=
  (validPerm_fields hp).1.1

theorem validPerm_bijOn {p : List Nat} (hp : validPerm p = true) :
    Set.BijOn (fun i : Nat => p[i]?.getD 16) (range 16) (range 16) := by
  obtain ⟨⟨len,_⟩,full⟩ := validPerm_fields hp
  have covers : range 16 ⊆ (range 16).image (fun i : Nat => p[i]?.getD 16) := by
    intro j hj
    have h : (move p 65535).testBit j = true := by
      rw [full]
      change Nat.testBit (2^16-1) j = true
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact mem_range.mp hj
    obtain ⟨i,hi,_,eq⟩ := (move_testBit p 65535 j).mp h
    rw [len] at hi
    exact mem_image.mpr ⟨i, mem_range.mpr hi, eq⟩
  have image_eq := (eq_of_subset_of_card_le covers card_image_le).symm
  exact (image_eq_iff_bijOn_of_card (Nat.le_refl _)).mp image_eq

theorem move_lt {p : List Nat} (hp : validPerm p = true) (x : Nat) :
    move p x < 65536 := by
  have small := (validPerm_fields hp).1.2
  clear hp
  change move p x < 2^16
  induction p generalizing x with
  | nil => rw [move]; decide
  | cons a p ih =>
    rw [List.forall_mem_cons] at small
    rw [move]
    apply Nat.or_lt_two_pow
    · split
      · exact Nat.pow_lt_pow_right (by decide) small.1
      · decide
    · apply ih
      exact small.2

theorem move_cells {p : List Nat} (hp : validPerm p = true) (x : Nat) :
    Column.cells (move p x) = (Column.cells x).image (fun i : Nat => p[i]?.getD 16) := by
  ext j
  rw [Column.mem_cells, move_testBit, validPerm_length hp, mem_image]
  constructor
  · rintro ⟨_,i,hi,hx,eq⟩
    exact ⟨i, Column.mem_cells.mpr ⟨hi,hx⟩, eq⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨lt,hx⟩ := Column.mem_cells.mp hi
    have dest := (validPerm_bijOn hp).1 (mem_range.mpr lt)
    exact ⟨mem_range.mp dest, i, lt, hx, rfl⟩

end Heavy
