module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Basic

@[expose] public section

/-- There are at least 33 values. Equality holds precisely for translates of nonzero integral dilates of {0, 1, 3, 4, 9, 10, 12} or {0, 1, 3, 7, 9, 10, 12}. -/
theorem Lemma028Comparator.sharp_minimum :
  ∀ A : Finset ℤ, A.card = 7 → (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y) → 33 ≤ (((A) ×ˢ
    (A)).image fun ij => 2 * ij.1 - ij.2).card ∧ ((((A) ×ˢ (A)).image fun ij => 2 * ij.1 -
    ij.2).card = 33 ↔ ∃ v h : ℤ, h ≠ 0 ∧ (A = ({0,1,3,4,9,10,12} : Finset ℤ).image (fun z : ℤ => v +
    h*z) ∨ A = ({0,1,3,7,9,10,12} : Finset ℤ).image (fun z : ℤ => v + h*z))) :=
  by sorry

/-- With at most 33 values the set belongs to the first family with minimum remaining count 27 or the second with minimum remaining count 26. Both start at 33. -/
theorem Lemma028Comparator.joint_minimum_profile :
  ∀ {A : Finset ℤ}, A.card = 7 → (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y) → (((A) ×ˢ
    (A)).image fun ij => 2 * ij.1 - ij.2).card ≤ 33 → ((∃ v h : ℤ, h ≠ 0 ∧ A = ({0,1,3,4,9,10,12} :
    Finset ℤ).image (fun z : ℤ => v + h*z)) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card =
    33 ∧ ((∀ i ∈ A, 27 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card) ∧ ∃ i
    ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card = 27)) ∨ ((∃ v h : ℤ, h
    ≠ 0 ∧ A = ({0,1,3,7,9,10,12} : Finset ℤ).image (fun z : ℤ => v + h*z)) ∧ (((A) ×ˢ (A)).image fun
    ij => 2 * ij.1 - ij.2).card = 33 ∧ ((∀ i ∈ A, 26 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij =>
    2 * ij.1 - ij.2).card) ∧ ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 -
    ij.2).card = 26)) :=
  by sorry

/-- Every single deletion loses fewer than seven values exactly for translates of nonzero integral dilates of {0, 1, 3, 4, 9, 10, 12}. -/
theorem Lemma028Comparator.loss_exception :
  ∀ A : Finset ℤ, A.card = 7 → (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y) → ((∀ i ∈ A, (((A)
    ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card < (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2
    * ij.1 - ij.2).card + 7) ↔ (∃ v h : ℤ, h ≠ 0 ∧ A = ({0,1,3,4,9,10,12} : Finset ℤ).image (fun z :
    ℤ => v + h*z))) :=
  by sorry
