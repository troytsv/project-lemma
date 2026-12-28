module

public import Lemma040.Plane

@[expose] public section

namespace Cov.Occ

/-- A higher label is present while an interchangeable lower label is absent. -/
def Inversion (A : List Nat) (x : Nat) : Prop :=
  ∃ i j : Nat, i < j ∧ j < 16 ∧ (∀ a ∈ A, a.testBit i = a.testBit j) ∧
    x.testBit i = false ∧ x.testBit j = true

private theorem misses_of {a x n : Nat} (bx : x < 2^n)
    (dis : ∀ i, i < n → x.testBit i = true → a.testBit i = false) :
    (misses a n).testBit x = true := by
  induction n generalizing x with
  | zero =>
    have e : x = 0 := by simpa using bx
    subst x
    simp [misses]
  | succ n ih =>
    change (if a.testBit n then misses a n else
      misses a n ||| (misses a n <<< (2^n))).testBit x = true
    by_cases lo : x < 2^n
    · have first := ih lo (fun i hi => dis i (Nat.lt_succ_of_lt hi))
      by_cases bit : a.testBit n = true
      · rw [ite_eq_left bit]
        exact first
      rw [ite_eq_right bit, Nat.testBit_or, Bool.or_eq_true]
      exact .inl first
    have le := Nat.le_of_not_lt lo
    have off := dis n (Nat.lt_succ_self n)
      (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt le bx)
    rw [ite_eq_right (Bool.eq_false_iff.mp off), Nat.testBit_or, Bool.or_eq_true]
    right
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    have small : x - 2^n < 2^n := by rw [Nat.pow_succ] at bx; omega
    refine ⟨le, ih small ?_⟩
    intro i hi xi
    rw [← Nat.testBit_two_pow_add_gt hi (x - 2^n), Nat.add_sub_of_le le] at xi
    exact dis i (Nat.lt_succ_of_lt hi) xi

private theorem absent {x i : Nat} (bx : x < 2^16) (hi : i < 16) :
    (misses (2^i) 16).testBit x = true ↔ x.testBit i = false := by
  constructor
  · intro hit
    apply Bool.eq_false_iff.mpr
    intro xi
    have bad := misses_sound bx hit i hi xi
    simp at bad
  · intro xi
    apply misses_of bx
    intro j _ xj
    simp [Nat.testBit_two_pow]
    intro e
    subst j
    simp [xi] at xj

def present (j : Nat) := misses 0 16 ^^^ misses (2^j) 16

private theorem present_iff {x j : Nat} (bx : x < 2^16) (hj : j < 16) :
    (present j).testBit x = true ↔ x.testBit j = true := by
  have full : (misses 0 16).testBit x = true := misses_of bx (by simp)
  have off : (misses (2^j) 16).testBit x = !(x.testBit j) := by
    apply Bool.eq_iff_iff.mpr
    rw [absent bx hj]
    simp
  rw [present, Nat.testBit_xor, full, off]
  cases x.testBit j <;> rfl

def lower (A : List Nat) (j i : Nat) : Nat :=
  if A.all (fun a => a.testBit i == a.testBit j) then misses (2^i) 16 else 0

private theorem lower_iff {A : List Nat} {x i j : Nat} (bx : x < 2^16) (hi : i < 16) :
    (lower A j i).testBit x = true ↔
      (∀ a ∈ A, a.testBit i = a.testBit j) ∧ x.testBit i = false := by
  unfold lower
  split
  next same =>
    simp only [List.all_eq_true, beq_iff_eq] at same
    rw [absent bx hi]
    exact ⟨fun h => ⟨same, h⟩, fun h => h.2⟩
  next diff =>
    simp only [List.all_eq_true, beq_iff_eq] at diff
    simp [diff]

def unionBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => unionBelow f n ||| f n

private theorem unionBelow_iff {f : Nat → Nat} {n x : Nat} :
    (unionBelow f n).testBit x = true ↔ ∃ i, i < n ∧ (f i).testBit x = true := by
  induction n with
  | zero => simp [unionBelow]
  | succ n ih =>
    rw [unionBelow, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hit⟩ | hit)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hit⟩
      · exact ⟨n, Nat.lt_succ_self n, hit⟩
    · rintro ⟨i, hi, hit⟩
      by_cases eq : i = n
      · subst i
        exact .inr hit
      exact .inl ⟨i, by omega, hit⟩

/-- For each higher label, intersect its presence plane with the union of
    the absence planes of all equivalent lower labels, including unused ones. -/
def forbidden (A : List Nat) : Nat :=
  unionBelow (fun j => present j &&& unionBelow (lower A j) j) 16

theorem forbidden_iff {A : List Nat} {x : Nat} (bx : x < 2^16) :
    (forbidden A).testBit x = true ↔ Inversion A x := by
  rw [forbidden, unionBelow_iff]
  constructor
  · rintro ⟨j, hj, hit⟩
    rw [Nat.testBit_and, Bool.and_eq_true, present_iff bx hj, unionBelow_iff] at hit
    obtain ⟨xj, i, hi, low⟩ := hit
    obtain ⟨same, xi⟩ := (lower_iff bx (Nat.lt_trans hi hj)).mp low
    exact ⟨i, j, hi, hj, same, xi, xj⟩
  · rintro ⟨i, j, hi, hj, same, xi, xj⟩
    refine ⟨j, hj, ?_⟩
    rw [Nat.testBit_and, Bool.and_eq_true, present_iff bx hj, unionBelow_iff]
    exact ⟨xj, i, hi, (lower_iff bx (Nat.lt_trans hi hj)).mpr ⟨same, xi⟩⟩

end Cov.Occ
