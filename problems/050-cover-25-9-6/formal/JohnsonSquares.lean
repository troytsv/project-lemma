import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Basic

/-! An integer sum of squares on a single level of a finite set.
The upper sets have size d+1 and the ground set has size 2d+1+a.
Only the incidence between levels d and d+1 is used. -/

set_option autoImplicit false

namespace JohnsonSquares
open Finset

/-- The two coefficients seen when extending a lower set meeting a fixed upper set
in i points. The subtraction takes place in the integers. -/
def Balanced (d a : ℕ) (k : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, i ≤ d →
    ((a : ℤ) + i) * k i + (((d + 1 : ℕ) : ℤ) - i) * k (i + 1) = 0

variable {α : Type*} [DecidableEq α]

/-- Only values of H on the indicated family are read. -/
def response (L : Finset (Finset α)) (k : ℕ → ℤ) (H : Finset α → ℤ) (U : Finset α) : ℤ :=
  ∑ V ∈ L, k (U ∩ V).card * H V

/-- Flag reversal keeps the changed point, so neither side has a multiplicity factor. -/
theorem reverse_flags (S : Finset α) (d : ℕ) (f : Finset α → Finset α → ℤ) :
    (∑ U ∈ S.powersetCard (d + 1), ∑ x ∈ U, f U (U.erase x)) =
      ∑ W ∈ S.powersetCard d, ∑ x ∈ S \ W, f (insert x W) W := by
  rw [sum_sigma' (σ := fun _ : Finset α => α) (S.powersetCard (d + 1))
        (fun U => U) (fun U x => f U (U.erase x)),
      sum_sigma' (σ := fun _ : Finset α => α) (S.powersetCard d)
        (fun W => S \ W) (fun W x => f (insert x W) W)]
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U, x⟩ hp
    have hU : U ∈ S.powersetCard (d + 1) := (mem_sigma.mp hp).1
    have hx : x ∈ U := (mem_sigma.mp hp).2
    obtain ⟨hu, hc⟩ := mem_powersetCard.mp hU
    have he : (U.erase x).card = d := by
      have h := card_erase_add_one (s := U) (a := x) hx
      exact Nat.add_right_cancel (h.trans hc)
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨Finset.Subset.trans (erase_subset x U) hu, he⟩,
      mem_sdiff.mpr ⟨hu hx, notMem_erase x U⟩⟩
  · rintro ⟨W, x⟩ hp
    have hW : W ∈ S.powersetCard d := (mem_sigma.mp hp).1
    have hx : x ∈ S \ W := (mem_sigma.mp hp).2
    obtain ⟨hw, hc⟩ := mem_powersetCard.mp hW
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hx
    have hi : (insert x W : Finset α).card = d + 1 := by
      rw [card_insert_of_notMem hn, hc]
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hs hw, hi⟩, mem_insert_self x W⟩
  · rintro ⟨U, x⟩ hp
    have hx : x ∈ U := (mem_sigma.mp hp).2
    change (⟨insert x (U.erase x), x⟩ : Σ _ : Finset α, α) = ⟨U, x⟩
    rw [insert_erase hx]
  · rintro ⟨W, x⟩ hp
    have hn : x ∉ W := (mem_sdiff.mp (mem_sigma.mp hp).2).2
    change (⟨(insert x W : Finset α).erase x, x⟩ : Σ _ : Finset α, α) = ⟨W, x⟩
    rw [erase_insert hn]
  · rintro ⟨U, x⟩ hp
    have hx : x ∈ U := (mem_sigma.mp hp).2
    change f U (U.erase x) = f (insert x (U.erase x)) (U.erase x)
    rw [insert_erase hx]

private theorem split_cost (A B : Finset α) (f : α → ℤ) (yes no : ℤ)
    (hy : ∀ x ∈ A, x ∈ B → f x = yes) (hn : ∀ x ∈ A, x ∉ B → f x = no) :
    ∑ x ∈ A, f x = ((A ∩ B).card : ℤ) * yes + ((A \ B).card : ℤ) * no := by
  have hy' : (∑ x ∈ A ∩ B, f x) = ∑ _x ∈ A ∩ B, yes :=
    sum_congr rfl fun x hx => hy x (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have hn' : (∑ x ∈ A \ B, f x) = ∑ _x ∈ A \ B, no :=
    sum_congr rfl fun x hx => hn x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  rw [← sum_inter_add_sum_sdiff A B f, hy', hn', sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul]

variable {S : Finset α} {d a : ℕ} {k : ℕ → ℤ}

/-- A column of the kernel sums to zero over the extensions of any lower face. -/
theorem extensions (size : S.card = d + d + 1 + a) (bal : Balanced d a k)
    {W V : Finset α} (hW : W ∈ S.powersetCard d) (hV : V ∈ S.powersetCard (d + 1)) :
    (∑ x ∈ S \ W, k (insert x W ∩ V).card) = 0 := by
  obtain ⟨hw, cw⟩ := mem_powersetCard.mp hW
  obtain ⟨hv, cv⟩ := mem_powersetCard.mp hV
  have count : ((S \ W) ∩ V) = V \ W := by
    rw [sdiff_inter_right_comm, inter_eq_right.mpr hv]
  have c₁ := card_sdiff_add_card_inter V W
  rw [inter_comm V W] at c₁
  have c₂ := card_sdiff_add_card_inter (S \ W) V
  rw [count] at c₂
  have c₃ := card_sdiff_add_card_eq_card hw
  have h₁ : ((V \ W).card : ℤ) = ((d + 1 : ℕ) : ℤ) - (W ∩ V).card := by omega
  have h₂ : (((S \ W) \ V).card : ℤ) = (a : ℤ) + (W ∩ V).card := by omega
  have hi : (W ∩ V).card ≤ d := by
    rw [← cw]
    exact card_le_card inter_subset_left
  rw [split_cost (S \ W) V (fun x => k (insert x W ∩ V).card)
    (k ((W ∩ V).card + 1)) (k (W ∩ V).card)]
  · rw [count, h₁, h₂, add_comm]
    exact bal _ hi
  · intro x hx h
    have he : insert x W ∩ V = insert x (W ∩ V) := by
      rw [insert_inter_distrib, insert_eq_of_mem h]
    have hn : x ∉ W ∩ V := fun h' => (mem_sdiff.mp hx).2 (mem_inter.mp h').1
    rw [he, card_insert_of_notMem hn]
  · intro x hx h
    have hn : x ∉ insert x W ∩ V := fun h' => h (mem_inter.mp h').2
    rw [← erase_eq_of_notMem hn, ← erase_inter, erase_insert (mem_sdiff.mp hx).2]

/-- The second incidence sum is diagonal after adding a times the original kernel. -/
theorem deletions (bal : Balanced d a k) {U V : Finset α}
    (cu : U.card = d + 1) (cv : V.card = d + 1) :
    (a : ℤ) * k (U ∩ V).card + (∑ x ∈ U, k ((U.erase x ∩ V).card + 1)) =
      if V = U then ((a : ℤ) + (d + 1 : ℕ)) * k (d + 1) else 0 := by
  have cost : (∑ x ∈ U, k ((U.erase x ∩ V).card + 1)) =
      ((U ∩ V).card : ℤ) * k (U ∩ V).card +
      ((U \ V).card : ℤ) * k ((U ∩ V).card + 1) := by
    refine split_cost U V (fun x => k ((U.erase x ∩ V).card + 1)) _ _ ?_ ?_
    · intro x hx h
      have hmem : x ∈ U ∩ V := mem_inter.mpr ⟨hx, h⟩
      rw [erase_inter, card_erase_add_one hmem]
    · intro x _ h
      have hn : x ∉ U ∩ V := fun h' => h (mem_inter.mp h').2
      rw [erase_inter, erase_eq_of_notMem hn]
  rw [cost, ← add_assoc, ← add_mul]
  by_cases e : V = U
  · subst V
    rw [ite_eq_left rfl, inter_self, cu, Finset.sdiff_self, card_empty, Nat.cast_zero,
      zero_mul, add_zero]
  · have hi : (U ∩ V).card ≤ d := by
      apply Nat.le_of_not_gt
      intro hgt
      have u : U ∩ V = U := eq_of_subset_of_card_le inter_subset_left (by omega)
      have v : U ∩ V = V := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact e (v.symm.trans u)
    have hrest : ((U \ V).card : ℤ) = ((d + 1 : ℕ) : ℤ) - (U ∩ V).card := by
      have h := card_sdiff_add_card_inter U V
      omega
    rw [ite_eq_right e, hrest]
    exact bal _ hi

/-- The two weight arrays are independent. Taking H = J gives a sum of squares. -/
theorem pairing (size : S.card = d + d + 1 + a) (bal : Balanced d a k)
    (H J : Finset α → ℤ) :
    let L := S.powersetCard (d + 1)
    (((a : ℤ) + (d + 1 : ℕ)) * k (d + 1)) * (∑ U ∈ L, H U * response L k J U) =
      (a : ℤ) * ∑ U ∈ L, response L k H U * response L k J U := by
  let L := S.powersetCard (d + 1)
  let G := response L k J
  let D := response L (fun i => k (i + 1)) H
  let b := ((a : ℤ) + (d + 1 : ℕ)) * k (d + 1)
  have column (W : Finset α) (hW : W ∈ S.powersetCard d) :
      (∑ x ∈ S \ W, G (insert x W)) = 0 := by
    change (∑ x ∈ S \ W, ∑ V ∈ L, k (insert x W ∩ V).card * J V) = 0
    rw [sum_comm]
    apply sum_eq_zero
    intro V hV
    rw [← sum_mul, extensions size bal hW hV, zero_mul]
  have row (U : Finset α) (hU : U ∈ L) :
      (a : ℤ) * response L k H U + (∑ x ∈ U, D (U.erase x)) = b * H U := by
    change (a : ℤ) * (∑ V ∈ L, k (U ∩ V).card * H V) +
      (∑ x ∈ U, ∑ V ∈ L, k ((U.erase x ∩ V).card + 1) * H V) =
        (((a : ℤ) + (d + 1 : ℕ)) * k (d + 1)) * H U
    rw [mul_sum, sum_comm, ← sum_add_distrib]
    have cu : U.card = d + 1 := (mem_powersetCard.mp hU).2
    rw [sum_eq_single_of_mem U hU]
    · rw [← sum_mul, ← mul_assoc, ← add_mul, deletions bal cu cu, ite_eq_left rfl]
    · intro V hV hn
      have cv : V.card = d + 1 := (mem_powersetCard.mp hV).2
      rw [← sum_mul, ← mul_assoc, ← add_mul, deletions bal cu cv, ite_eq_right hn, zero_mul]
  have mixed : (∑ U ∈ L, (∑ x ∈ U, D (U.erase x)) * G U) = 0 := by
    simp only [sum_mul]
    refine (reverse_flags S d (fun U W => D W * G U)).trans ?_
    apply sum_eq_zero
    intro W hW
    rw [← mul_sum, column W hW, mul_zero]
  change b * (∑ U ∈ L, H U * G U) = (a : ℤ) * ∑ U ∈ L, response L k H U * G U
  calc
    _ = (a : ℤ) * (∑ U ∈ L, response L k H U * G U) +
        (∑ U ∈ L, (∑ x ∈ U, D (U.erase x)) * G U) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro U hU
      rw [← mul_assoc, ← row U hU, add_mul, mul_assoc]
    _ = _ := by rw [mixed, add_zero]

theorem nonnegative (size : S.card = d + d + 1 + a) (bal : Balanced d a k)
    (pos : 0 < k (d + 1)) (H : Finset α → ℤ) :
    let L := S.powersetCard (d + 1)
    0 ≤ ∑ U ∈ L, H U * response L k H U := by
  have scale : 0 < (a : ℤ) + (d + 1 : ℕ) := by omega
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos scale pos)
  rw [pairing size bal H H]
  exact mul_nonneg (by omega) (sum_nonneg fun _ _ => mul_self_nonneg _)

/-- 77520 times the Johnson kernel, indexed by intersection size. -/
def coeff25 : ℕ → ℤ
  | 0 => -5
  | 1 => 16
  | 2 => -68
  | 3 => 408
  | 4 => -3876
  | 5 => 77520
  | _ => 0

theorem balanced25 : Balanced 4 16 coeff25 := by
  intro i hi
  have rows : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases rows with rfl | rfl | rfl | rfl | rfl <;> decide

def fives : Finset (Finset (Fin 25)) := (univ : Finset (Fin 25)).powersetCard 5

private theorem size25 : (univ : Finset (Fin 25)).card = 4 + 4 + 1 + 16 :=
  Finset.card_fin 25

theorem certificate25 (H J : Finset (Fin 25) → ℤ) :
    1627920 * (∑ U ∈ fives, H U * response fives coeff25 J U) =
      16 * ∑ U ∈ fives, response fives coeff25 H U * response fives coeff25 J U := by
  have scale : ((16 : ℤ) + (4 + 1 : ℕ)) * coeff25 (4 + 1) = 1627920 := by decide
  rw [← scale]
  exact pairing size25 balanced25 H J

/-- The only input is a weight for each possible face. No sign condition is needed. -/
theorem positive25 (H : Finset (Fin 25) → ℤ) :
    0 ≤ ∑ U ∈ fives, H U * (∑ V ∈ fives, coeff25 (U ∩ V).card * H V) :=
  nonnegative size25 balanced25 (by decide) H

-- Scalar checks after counting the 21 extensions of one four-set.
-- The three cases use all extensions, omit one, or reduce the diagonal by one.
example :
    21 * (coeff25 5 + 20 * coeff25 4) = 0 ∧
    20 * (coeff25 5 + 19 * coeff25 4) = 77520 ∧
    21 * (coeff25 5 - 1 + 20 * coeff25 4) = -21 := by decide

end JohnsonSquares
