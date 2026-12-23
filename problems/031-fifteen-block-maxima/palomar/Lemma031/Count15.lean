module

public import Lemma031.Core15

@[expose] public section

open Finset
namespace Stars15

/-- An ordered pair contributes once at each common site in the chosen set. -/
private theorem pair_stars (A : Family) (u : Edge) (w : Edge → Edge → ℕ) :
    (∑ x ∈ u, ∑ p ∈ star A x, ∑ q ∈ star A x, w p q) =
      ∑ p ∈ A, ∑ q ∈ A, (u ∩ (p ∩ q)).card * w p q := by
  calc
    _ = ∑ x ∈ u, ∑ p ∈ A, ∑ q ∈ A, if x ∈ p ∩ q then w p q else 0 := by
      apply sum_congr rfl
      intro x _
      rw [star, sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : x ∈ p
      · simp [h, sum_filter]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [← sum_filter, show u.filter (fun x => x ∈ p ∩ q) = u ∩ (p ∩ q) by ext x; simp]
      simp

theorem sum_deg (A : Family) (ha : ∀ p ∈ A, p.card = 4) :
    (∑ x, deg A x) = 4 * A.card := by
  calc
    _ = ∑ x : Site, ∑ p ∈ A, if x ∈ p then 1 else 0 := by
      simp [deg,star]
    _ = ∑ _p ∈ A, 4 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter, show univ.filter (fun x => x ∈ p) = p by ext x; simp]
      simp [ha p hp]
    _ = _ := by simp [Nat.mul_comm]

theorem ordered_eq (A : Family) (ha : ∀ p ∈ A, p.card = 4)
    (hi : ∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty) :
    (∑ x, deg A x * deg A x) = A.card * (A.card + 3) + ordered A := by
  have row (p : Edge) (hp : p ∈ A) :
      (∑ q ∈ A, (p ∩ q).card) = A.card + 3 + ∑ q ∈ A, extra p q := by
    calc
      _ = ∑ q ∈ A, (1 + (if p = q then 3 else 0) + extra p q) := by
        apply sum_congr rfl
        intro q hq
        by_cases h : p = q
        · subst q
          simp [extra,ha p hp]
        · have hpos := card_pos.mpr (hi p hp q hq)
          rw [extra,ite_eq_right h,ite_eq_right h]
          omega
      _ = _ := by simp [sum_add_distrib,hp]
  calc
    _ = ∑ p ∈ A, ∑ q ∈ A, (p ∩ q).card := by
      simpa [deg] using pair_stars A univ (fun _ _ => 1)
    _ = ∑ p ∈ A, (A.card + 3 + ∑ q ∈ A, extra p q) := sum_congr rfl row
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ordered]

private theorem pair_count (B : Family) :
    2 * (B.card - 1) ≤ ∑ p ∈ B, ∑ q ∈ B, if p = q then 0 else 1 := by
  have row (p : Edge) (hp : p ∈ B) :
      (∑ q ∈ B, if p = q then 0 else 1) = B.card - 1 := by
    rw [← sum_erase_add B (fun q => if p = q then 0 else 1) hp]
    simp only [ite_true, add_zero]
    calc
      _ = ∑ _q ∈ B.erase p, 1 := sum_congr rfl fun q hq => ite_eq_right (mem_erase.mp hq).1.symm
      _ = _ := by simp [card_erase_of_mem hp]
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
  by_cases h : 2 ≤ B.card
  · exact Nat.mul_le_mul_right _ h
  · rw [show B.card - 1 = 0 by omega, mul_zero, mul_zero]

/-- Repeated off-center slots are bounded by the ordered extra contacts in a star. -/
theorem star_lost (A : Family) (x : Site) : 2 * lost A x ≤ ordered (star A x) := by
  let w (p q : Edge) : ℕ := if p = q then 0 else 1
  rw [lost, mul_sum]
  calc
    _ ≤ ∑ y ∈ univ.erase x, ∑ p ∈ star (star A x) y, ∑ q ∈ star (star A x) y, w p q :=
      sum_le_sum fun y _ => pair_count (star (star A x) y)
    _ = _ := by
      rw [pair_stars, ordered]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      have hx : x ∈ p ∩ q := mem_inter.mpr ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
      have he : univ.erase x ∩ (p ∩ q) = (p ∩ q).erase x := by
        ext y
        simp
      rw [he,card_erase_of_mem hx]
      by_cases h : p = q <;> simp [w,extra,h]

private theorem bound_lost (A : Family) (m : ℕ)
    (h : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (p ∩ q).card ≤ m) :
    2 * (∑ x, lost A x) ≤ m * ordered A := by
  calc
    _ ≤ ∑ x, ordered (star A x) := by rw [mul_sum]; exact sum_le_sum fun x _ => star_lost A x
    _ = ∑ p ∈ A, ∑ q ∈ A, (p ∩ q).card * extra p q := by
      simpa only [ordered,univ_inter] using pair_stars A univ extra
    _ ≤ _ := by
      rw [ordered,mul_sum]
      apply sum_le_sum
      intro p hp
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      by_cases he : p = q
      · simp [extra,he]
      exact Nat.mul_le_mul_right _ (h p hp q hq he)

theorem small_lost (A : Family) (low : ordered A ≤ 2) :
    2 * (∑ x, lost A x) ≤ 2 * ordered A := by
  apply bound_lost
  intro p hp q hq ne
  have sub : ({p,q} : Family) ⊆ A := by simp [insert_subset_iff,hp,hq]
  let f (a : Edge) := ∑ b ∈ A, extra a b
  have tot : (∑ a ∈ ({p,q} : Family), f a) ≤ ordered A := sum_le_sum_of_subset sub
  rw [sum_pair ne] at tot
  have left : extra p q ≤ f p := single_le_sum (fun _ _ => Nat.zero_le _) hq
  have right : extra q p ≤ f q := single_le_sum (fun _ _ => Nat.zero_le _) hp
  simp only [extra,ite_eq_right ne,ite_eq_right (Ne.symm ne),inter_comm q p] at left right
  omega

theorem sum_lost (A : Family) (ha : ∀ p ∈ A, p.card = 4) :
    2 * (∑ x, lost A x) ≤ 3 * ordered A := by
  apply bound_lost
  intro p hp q hq he
  have h3 : (p ∩ q).card ≤ 3 := by
    by_contra! bad
    have h4 : 4 ≤ (p ∩ q).card := by omega
    have h1 : p ∩ q = p := eq_of_subset_of_card_le inter_subset_left (by rw [ha p hp]; exact h4)
    have h2 : p ∩ q = q := eq_of_subset_of_card_le inter_subset_right (by rw [ha q hq]; exact h4)
    exact he (h1.symm.trans h2)
  exact h3

end Stars15
