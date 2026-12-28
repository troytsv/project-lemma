module

public import Lemma039.Mass
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

/-- The reciprocal divisor sum already contains the expansion over squarefree divisors. -/
theorem squarefree_part :
    ∏ p ∈ m.primeFactors, (1 + (p:ℚ)⁻¹) ≤ sigma m := by
  let f (t : Finset ℕ) := ∏ p ∈ t, p
  have inv {t : Finset ℕ} (ht : t ∈ m.primeFactors.powerset) : (f t).primeFactors = t :=
    Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h))
  have hi : Set.InjOn f (↑m.primeFactors.powerset) := by
    intro s hs t ht he
    exact (inv hs).symm.trans ((congrArg Nat.primeFactors he).trans (inv ht))
  have hs : m.primeFactors.powerset.image f ⊆ m.divisors := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨dvd_trans
      (prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.mp ht))
      (Nat.prod_primeFactors_dvd _), NeZero.ne _⟩
  unfold sigma
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  rw [prod_one_add, sum_image hi]
  exact le_of_eq (sum_congr rfl fun t _ => by rw [prod_inv_distrib, one_div, show f t = ∏ p ∈ t, p from rfl,
    Nat.cast_prod])

/-- Removing any factors from the telescoping product over all integers can only increase it. -/
theorem sieve (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p ∧ p ≤ n+1) :
    ((n:ℚ)+2)/(2*((n:ℚ)+1)) ≤ ∏ p ∈ s, (1 - (p:ℚ)⁻¹^2) := by
  induction n generalizing s with
  | zero =>
    have h : s = ∅ := eq_empty_of_forall_notMem (fun p hp => by have := hs p hp; omega)
    norm_num [h]
  | succ n ih =>
    have ha : (0:ℚ) ≤ 1 - ((n:ℚ)+2)⁻¹^2 := by
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℚ) n]
    have he : (((n+1 : ℕ):ℚ)+2)/(2*(((n+1 : ℕ):ℚ)+1)) =
        (1 - ((n:ℚ)+2)⁻¹^2) * (((n:ℚ)+2)/(2*((n:ℚ)+1))) := by
      push_cast
      field_simp
      ring
    rw [he]
    by_cases hp : n+2 ∈ s
    · rw [← prod_erase_mul _ _ hp, mul_comm _ (1 - ((↑(n+2 : ℕ)):ℚ)⁻¹^2)]
      push_cast
      apply mul_le_mul_of_nonneg_left _ ha
      apply ih
      intro p h
      have ⟨hn,ht⟩ := mem_erase.mp h
      have := hs p ht
      omega
    · exact le_trans (mul_le_of_le_one_left (by positivity)
        (by exact sub_le_self _ (sq_nonneg _))) (ih s (by
          intro p h
          have := hs p h
          have hn : p ≠ n+2 := by rintro rfl; contradiction
          omega))

theorem ratio_le : (m:ℚ) / m.totient ≤ 2 * sigma m := by
  have hp := NeZero.pos m
  have hp' : 0 < (m.totient:ℚ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have h := sieve m m.primeFactors (fun p h =>
    ⟨(Nat.prime_of_mem_primeFactors h).two_le, (Nat.le_of_mem_primeFactors h).trans (Nat.le_succ _)⟩)
  have h₀ : (1:ℚ)/2 ≤ ∏ p ∈ m.primeFactors, (1 - (p:ℚ)⁻¹^2) := by
    apply le_trans _ h
    field_simp
    linarith
  rw [div_le_iff₀ hp']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left squarefree_part (by norm_num : (0:ℚ) ≤ 2)) hp'.le)
  have eq : (∏ p ∈ m.primeFactors, (1+(p:ℚ)⁻¹)) * (∏ p ∈ m.primeFactors, (1-(p:ℚ)⁻¹)) =
      ∏ p ∈ m.primeFactors, (1 - (p:ℚ)⁻¹^2) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by ring
  rw [Nat.totient_eq_mul_prod_factors]
  rw [← eq] at h₀
  linarith [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℚ) m)]

end LatinGrid

