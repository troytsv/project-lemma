module

public import Mathlib.Tactic

@[expose] public section

namespace SurviveSeven
open Finset

private def out (q : ℤ × ℤ) : ℤ := 2*q.1-q.2
private def vals (A : Finset ℤ) := (A ×ˢ A).image out
private def pairs (A : Finset ℤ) (r : ℤ) := (A ×ˢ A).filter fun q => out q = r
private def live (A : Finset ℤ) (r : ℤ) := A.filter fun z => r ∈ vals (A.erase z)

/-- Count all ordered pairs, including the diagonal. If r has exactly one
representation, its two arguments both matter, except for a diagonal pair. -/
private theorem per_value {A : Finset ℤ} (n : A.card = 7) {r : ℤ} (hr : r ∈ vals A) :
    (live A r).card ≤ 2 * (pairs A r).card + 3 + (if r ∈ A then 1 else 0) := by
  obtain ⟨q,hq,eq⟩ := mem_image.mp hr
  have member : q ∈ pairs A r := mem_filter.mpr ⟨hq,eq⟩
  have pos := card_pos.mpr ⟨q,member⟩
  have sub : live A r ⊆ A := filter_subset _ _
  by_cases unique : (pairs A r).card = 1
  · obtain ⟨ha,hb⟩ := mem_product.mp hq
    have avoid : ∀ z ∈ live A r, q.1 ≠ z ∧ q.2 ≠ z := by
      intro z hz
      obtain ⟨p,hp,ep⟩ := mem_image.mp (mem_filter.mp hz).2
      obtain ⟨i,j⟩ := mem_product.mp hp
      have hm : p ∈ pairs A r := mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_of_mem_erase i,mem_of_mem_erase j⟩,ep⟩
      have peq := card_le_one.mp unique.le p hm q member
      subst p
      exact ⟨(mem_erase.mp i).1,(mem_erase.mp j).1⟩
    by_cases diag : q.1 = q.2
    · have mem : r ∈ A := by
        have e : r = q.1 := by unfold out at eq; omega
        exact e.symm ▸ ha
      have small : live A r ⊆ A.erase q.1 := by
        intro z hz
        exact mem_erase.mpr ⟨(avoid z hz).1.symm,sub hz⟩
      have bound := card_le_card small
      rw [card_erase_of_mem ha,n] at bound
      rw [ite_eq_left mem]
      omega
    · have small : live A r ⊆ (A.erase q.1).erase q.2 := by
        intro z hz
        exact mem_erase.mpr ⟨(avoid z hz).2.symm,mem_erase.mpr ⟨(avoid z hz).1.symm,sub hz⟩⟩
      have bound := card_le_card small
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm diag,hb⟩),card_erase_of_mem ha,n] at bound
      omega
  · have := card_le_card sub
    omega

private theorem count_twice (A : Finset ℤ) :
    (∑ z ∈ A, (vals (A.erase z)).card) = ∑ r ∈ vals A, (live A r).card := by
  calc
    _ = ∑ z ∈ A, ∑ r ∈ vals A, if r ∈ vals (A.erase z) then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro z _
      apply card_eq_sum_ite
      apply image_mono
      exact product_subset_product (erase_subset _ _) (erase_subset _ _)
    _ = ∑ r ∈ vals A, ∑ z ∈ A, if r ∈ vals (A.erase z) then (1 : ℕ) else 0 := sum_comm
    _ = _ := by simp only [sum_boole,Nat.cast_id,live]

/-- The bound counts surviving values across all seven actual deletions.
It does not assume progression-freeness. -/
theorem total (A : Finset ℤ) (n : A.card = 7) :
    (∑ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image fun q => 2*q.1-q.2).card)
      ≤ 105 + 3 * ((A ×ˢ A).image fun q => 2*q.1-q.2).card := by
  have mass : (∑ r ∈ vals A, (pairs A r).card) = 49 := by
    unfold vals pairs
    rw [← card_eq_sum_card_image out (A ×ˢ A),card_product,n]
  have sub : A ⊆ vals A := by
    intro a ha
    exact mem_image.mpr ⟨(a,a),mem_product.mpr ⟨ha,ha⟩,by simp [out]; ring⟩
  have diag : (∑ r ∈ vals A, if r ∈ A then (1:ℕ) else 0) = 7 :=
    (card_eq_sum_ite sub).symm.trans n
  change (∑ z ∈ A, (vals (A.erase z)).card) ≤ 105 + 3*(vals A).card
  rw [count_twice]
  refine (sum_le_sum fun _ hr => per_value n hr).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,mass,diag,sum_const,smul_eq_mul]
  omega

theorem high (A : Finset ℤ) (n : A.card = 7)
    (hi : 37 ≤ ((A ×ˢ A).image fun p => 2*p.1-p.2).card) :
    ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun p => 2*p.1-p.2).card + 7 ≤
      ((A ×ˢ A).image fun p => 2*p.1-p.2).card := by
  change 37 ≤ (vals A).card at hi
  change ∃ i ∈ A, (vals (A.erase i)).card + 7 ≤ (vals A).card
  by_contra! bad
  have bound : (∑ _i ∈ A, ((vals A).card - 6)) ≤ ∑ i ∈ A, (vals (A.erase i)).card := by
    apply sum_le_sum
    intro i hi'
    have := bad i hi'
    omega
  have both : (∑ _i ∈ A, ((vals A).card - 6)) ≤ 105 + 3*(vals A).card :=
    bound.trans (total A n)
  rw [sum_const,n,smul_eq_mul] at both
  omega

end SurviveSeven
