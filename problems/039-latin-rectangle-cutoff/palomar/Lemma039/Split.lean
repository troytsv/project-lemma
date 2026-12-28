module

public import Lemma039.Independent

@[expose] public section

open Finset
namespace LatinGrid

private theorem split_sq (n : ℕ) :
    (∑ d ∈ Ioc 0 n, (1 : ℚ) / (d : ℚ)^2) ≤
      2 - 2 / ((n : ℚ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    push_cast
    have hs : (1 : ℚ) / ((n : ℚ) + 1)^2 ≤
        2 / ((n : ℚ) + 1) - 2 / ((n : ℚ) + 1 + 1) := by
      field_simp
      nlinarith only [Nat.cast_nonneg (α := ℚ) n]
    linarith only [ih, hs]

private theorem split_mass (n : ℕ) :
    (∑ a ∈ Ioc 0 n, sigma a) ≤ 2 * (n : ℚ) := by
  have H (a : ℕ) (ha : a ∈ Ioc 0 n) :
      sigma a = ∑ d ∈ Ioc 0 n, if d ∣ a then 1 / (d : ℚ) else 0 := by
    obtain ⟨ha0, han⟩ := mem_Ioc.mp ha
    have he : a.divisors = (Ioc 0 n).filter (fun d => d ∣ a) := by
      ext d
      constructor
      · intro h
        have hd := Nat.dvd_of_mem_divisors h
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors h,
          (Nat.le_of_dvd ha0 hd).trans han⟩, hd⟩
      · intro h
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, ha0.ne'⟩
    rw [sigma, he, sum_filter]
  have he : (∑ a ∈ Ioc 0 n, sigma a) =
      ∑ a ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n,
        if d ∣ a then 1 / (d : ℚ) else 0 := sum_congr rfl H
  rw [he, sum_comm]
  calc
    _ ≤ ∑ d ∈ Ioc 0 n, (n : ℚ) * (1 / (d : ℚ)^2) := by
      apply sum_le_sum
      intro d hd
      rw [← sum_filter (s := Ioc 0 n) (fun a => d ∣ a)
        (fun _ => 1 / (d : ℚ)), sum_const, nsmul_eq_mul,
        Nat.Ioc_filter_dvd_card_eq_div]
      have hd0 := (mem_Ioc.mp hd).1
      have h : ((n / d : ℕ) : ℚ) * (d : ℚ) ≤ (n : ℚ) := by
        exact_mod_cast Nat.div_mul_le_self n d
      field_simp
      linarith only [h]
    _ ≤ _ := by
      rw [← mul_sum, mul_comm (2 : ℚ)]
      exact mul_le_mul_of_nonneg_left
        ((split_sq n).trans (sub_le_self _ (by positivity))) (by positivity)

theorem good_split (k : ℕ) (hk : 2 ≤ k) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = k ∧ sigma a ≤ 4 ∧ sigma b ≤ 4 := by
  let n := k - 1
  have hn : n + 1 = k := by
    dsimp [n]
    omega
  have hne : (Ioc 0 n).Nonempty :=
    ⟨1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have hf (i : ℕ) (hi : i ∈ Ioc 0 n) : k - i ∈ Ioc 0 n := by
    obtain ⟨hi0, hin⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hff (i : ℕ) (hi : i ∈ Ioc 0 n) : k - (k - i) = i := by
    have := (mem_Ioc.mp hi).2
    omega
  have href : (∑ i ∈ Ioc 0 n, sigma (k - i)) = ∑ i ∈ Ioc 0 n, sigma i :=
    sum_nbij' (fun i => k - i) (fun i => k - i) hf hf hff hff (fun _ _ => rfl)
  have hsmall : ∃ i ∈ Ioc 0 n, sigma i + sigma (k - i) ≤ 4 := by
    by_contra h
    have hlt : (∑ _i ∈ Ioc 0 n, (4 : ℚ)) <
        ∑ i ∈ Ioc 0 n, (sigma i + sigma (k - i)) := by
      apply sum_lt_sum_of_nonempty hne
      intro i hi
      exact lt_of_not_ge (fun hle => h ⟨i, hi, hle⟩)
    rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero,
      sum_add_distrib, href] at hlt
    linarith only [hlt, split_mass n]
  obtain ⟨i, hi, h⟩ := hsmall
  have hnon (d : ℕ) : 0 ≤ sigma d := by
    unfold sigma
    apply sum_nonneg
    intro j hj
    have := Nat.pos_of_mem_divisors hj
    positivity
  refine ⟨i, k - i, (mem_Ioc.mp hi).1, (mem_Ioc.mp (hf i hi)).1, ?_, ?_, ?_⟩
  · have := (mem_Ioc.mp hi).2
    omega
  · linarith only [h, hnon (k - i)]
  · linarith only [h, hnon i]

end LatinGrid
