import Capped

open Finset
open scoped BigOperators

namespace LatinTail

private theorem triangular (k : ℕ) :
    2 * (∑ d ∈ range k, ((k : ℚ) - d)) = (k : ℚ) * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ']
    push_cast
    simp_rw [show ∀ d : ℕ, (k : ℚ) + 1 - (d + 1) = k - (d : ℚ) by intro d; ring]
    simp only [sub_zero]
    nlinarith only [ih]

private theorem kernel_row {n : ℕ} (p : Equiv.Perm (Fin n)) (u : Fin n) (k : ℕ) :
    (∑ v, max ((k : ℚ) - rankDist p u v) 0) ≤ (k : ℚ)^2 := by
  let a := (p u).val
  let f (j : Fin n) := max ((k : ℚ) - |(a : ℚ) - j.val|) 0
  change (∑ v, f (p v)) ≤ _
  rw [Equiv.sum_comp p f]
  let L := univ.filter (fun j : Fin n => j.val < a ∧ a - j.val ≤ k)
  let R := univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val - a < k)
  have left : (∑ j ∈ L, f j) ≤ ∑ d ∈ range k, ((k : ℚ) - (d + 1)) := by
    apply sum_le_sum_of_injOn (fun j : Fin n => a - j.val - 1)
    · intro i hi j hj he
      simp only [L, coe_filter, Set.mem_ofPred_eq] at hi hj
      dsimp only at he
      apply Fin.ext
      omega
    · intro d hd
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
      simp only [L, mem_filter, mem_univ, true_and] at hj
      exact mem_range.mpr (by omega)
    · intro j hj
      simp only [L, mem_filter, mem_univ, true_and] at hj
      have he : a - j.val - 1 + 1 = a - j.val := by omega
      have hc : ((a - j.val : ℕ) : ℚ) ≤ k := by exact_mod_cast hj.2
      have hja : j.val ≤ a := by omega
      have hc' : (j.val : ℚ) ≤ a := by exact_mod_cast hja
      unfold f
      rw [abs_of_nonneg (sub_nonneg.mpr hc'), ← Nat.cast_sub hja, max_eq_left (sub_nonneg.mpr hc)]
      simpa only [Nat.cast_add, Nat.cast_one] using (show (k : ℚ) - (a - j.val : ℕ) ≤
          (k : ℚ) - ((a - j.val - 1 + 1 : ℕ) : ℚ) by rw [he])
    · intro d hd _
      have h : d + 1 ≤ k := by have := mem_range.mp hd; omega
      exact sub_nonneg.mpr (by exact_mod_cast h)
  have right : (∑ j ∈ R, f j) ≤ ∑ d ∈ range k, ((k : ℚ) - d) := by
    apply sum_le_sum_of_injOn (fun j : Fin n => j.val - a)
    · intro i hi j hj he
      simp only [R, coe_filter, Set.mem_ofPred_eq] at hi hj
      dsimp only at he
      apply Fin.ext
      omega
    · intro d hd
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
      simp only [R, mem_filter, mem_univ, true_and] at hj
      exact mem_range.mpr hj.2
    · intro j hj
      simp only [R, mem_filter, mem_univ, true_and] at hj
      have hc : ((j.val - a : ℕ) : ℚ) ≤ k := by exact_mod_cast hj.2.le
      have hc' : (a : ℚ) ≤ j.val := by exact_mod_cast hj.1
      unfold f
      rw [abs_of_nonpos (sub_nonpos.mpr hc'), neg_sub, ← Nat.cast_sub hj.1,
        max_eq_left (sub_nonneg.mpr hc)]
    · intro d hd _
      exact sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hd).le)
  have split : (∑ j, f j) = (∑ j ∈ L, f j) + ∑ j ∈ R, f j := by
    unfold L R
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : j.val < a
    · have hja : j.val ≤ a := by omega
      have hc : (j.val : ℚ) ≤ a := by exact_mod_cast hja
      by_cases h : a - j.val ≤ k
      · simp [hj,h,not_le.mpr hj]
      · have hc' : (k : ℚ) ≤ ((a - j.val : ℕ) : ℚ) := by exact_mod_cast (show k ≤ a - j.val by omega)
        have hz : f j = 0 := by
          unfold f
          rw [abs_of_nonneg (sub_nonneg.mpr hc), ← Nat.cast_sub hja, max_eq_right (sub_nonpos.mpr hc')]
        simp [hz]
    · have hja : a ≤ j.val := by omega
      have hc : (a : ℚ) ≤ j.val := by exact_mod_cast hja
      by_cases h : j.val - a < k
      · simp [hj,h,hja]
      · have hc' : (k : ℚ) ≤ ((j.val - a : ℕ) : ℚ) := by exact_mod_cast (show k ≤ j.val - a by omega)
        have hz : f j = 0 := by
          unfold f
          rw [abs_of_nonpos (sub_nonpos.mpr hc), neg_sub, ← Nat.cast_sub hja, max_eq_right (sub_nonpos.mpr hc')]
        simp [hz]
  have shift : (∑ d ∈ range k, ((k : ℚ) - (d + 1))) =
      (∑ d ∈ range k, ((k : ℚ) - d)) - k := by
    simp_rw [show ∀ d : ℕ, (k : ℚ) - (d + 1) = (k - (d : ℚ)) - 1 by intro d; ring]
    rw [sum_sub_distrib]
    simp
  rw [split]
  nlinarith [triangular k]


private theorem sum_below {n : ℕ} (q : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    (∑ i, if (q i).val < m then (1 : ℚ) else 0) = m := by
  rw [Equiv.sum_comp q (fun i => if i.val < m then (1 : ℚ) else 0)]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then (1 : ℚ) else 0)]
  nth_rw 1 [show n = m + (n-m) by omega]
  rw [sum_range_add]
  have e₁ : (∑ i ∈ range m, if i < m then (1 : ℚ) else 0) = m := by
    calc
      _ = ∑ _i ∈ range m, (1 : ℚ) := by
        apply sum_congr rfl
        intro i hi
        simp [mem_range.mp hi]
      _ = _ := by simp
  rw [e₁]
  simp

theorem endpoint_penalty {n : ℕ} (p q : Equiv.Perm (Fin n)) (h k : ℕ)
    (hh : n ≤ 2*h) (hn : h ≤ n) :
    (∑ u, ∑ v, if (h : ℚ) < rankDist q u v
      then max ((k : ℚ) - rankDist p u v) 0 else 0) ≤ ((n-h : ℕ) : ℚ)*(k : ℚ)^2 := by
  let K (i j : Fin n) := max ((k : ℚ) - rankDist p i j) 0
  let l (i : Fin n) := if (q i).val < n-h then (1 : ℚ) else 0
  let r (i : Fin n) := if h ≤ (q i).val then (1 : ℚ) else 0
  let s (i : Fin n) := l i + r i
  let d (i : Fin n) := l i - r i
  have hl : (∑ i, l i) = ((n-h : ℕ) : ℚ) := sum_below q (n-h) (by omega)
  have hr : (∑ i, r i) = ((n-h : ℕ) : ℚ) := by
    have e (i : Fin n) : r i = 1 - (if (q i).val < h then (1 : ℚ) else 0) := by
      unfold r
      split <;> rename_i hi
      · rw [ite_eq_right (by omega)]
        ring
      · rw [ite_eq_left (by omega)]
        ring
    simp_rw [e, sum_sub_distrib]
    rw [sum_below q h hn, Nat.cast_sub hn]
    simp
  have hs : (∑ i, s i) = 2 * ((n-h : ℕ) : ℚ) := by
    simp only [s, sum_add_distrib, hl, hr]
    ring
  have hd : (∑ i, d i) = 0 := by simp [d, sum_sub_distrib, hl, hr]
  have hs0 (i : Fin n) : 0 ≤ s i := by
    unfold s l r
    split <;> split <;> norm_num
  have hs1 (i : Fin n) : s i ≤ 1 := by
    unfold s l r
    split <;> rename_i hi <;> split <;> rename_i hj
    · omega
    all_goals norm_num
  have dpos : 0 ≤ ∑ i, ∑ j, d i * d j * K i j := by
    have e (i j : Fin n) :
        d i * d j * K i j = d i * (d j * (k : ℚ)) - d i * d j * min (rankDist p i j) k := by
      have hK : K i j = (k : ℚ) - min (rankDist p i j) k := by
        unfold K
        rcases le_total (rankDist p i j) (k : ℚ) with hle | hle
        · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
        · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
      rw [hK]
      ring
    simp_rw [e, sum_sub_distrib]
    simp only [← sum_mul, ← mul_sum, hd, zero_mul, mul_zero, sum_const_zero, zero_sub]
    exact capped_nonneg p d hd k
  have upper : (∑ i, ∑ j, s i * s j * K i j) ≤ 2 * ((n-h : ℕ) : ℚ) * (k : ℚ)^2 := by
    calc
      _ ≤ ∑ i, ∑ j, s i * K i j := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        have hk : 0 ≤ K i j := le_max_right _ _
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hs1 j) (hs0 i)) hk
      _ ≤ ∑ i, s i * (k : ℚ)^2 := by
        apply sum_le_sum
        intro i _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (kernel_row p i k) (hs0 i)
      _ = _ := by rw [← sum_mul, hs]
  let P (i j : Fin n) := if (h : ℚ) < rankDist q i j then K i j else 0
  have pointwise (i j : Fin n) : 2 * P i j ≤ s i * s j * K i j - d i * d j * K i j := by
    have e : s i * s j * K i j - d i * d j * K i j =
        2 * (l i * r j + r i * l j) * K i j := by
      unfold s d
      ring
    rw [e]
    unfold P
    by_cases hdij : (h : ℚ) < rankDist q i j
    · rw [ite_eq_left hdij]
      unfold rankDist at hdij
      rcases lt_abs.mp hdij with h₁ | h₂
      · have ho : (q j).val + h < (q i).val := by
          have ho' : ((q j).val : ℚ) + h < (q i).val := by linarith
          exact_mod_cast ho'
        have hj : (q j).val < n-h := by have := (q i).isLt; omega
        have hi : h ≤ (q i).val := by omega
        have hi' : ¬(q i).val < n-h := by omega
        have hj' : ¬h ≤ (q j).val := by omega
        simp [l,r,hi,hj,hi',hj']
      · have ho : (q i).val + h < (q j).val := by
          have ho' : ((q i).val : ℚ) + h < (q j).val := by linarith
          exact_mod_cast ho'
        have hi : (q i).val < n-h := by have := (q j).isLt; omega
        have hj : h ≤ (q j).val := by omega
        have hj' : ¬(q j).val < n-h := by omega
        have hi' : ¬h ≤ (q i).val := by omega
        simp [l,r,hi,hj,hi',hj']
    · rw [ite_eq_right hdij]
      have lp (u : Fin n) : 0 ≤ l u := by unfold l; split <;> norm_num
      have rp (u : Fin n) : 0 ≤ r u := by unfold r; split <;> norm_num
      have kp : 0 ≤ K i j := le_max_right _ _
      simp only [mul_zero]
      positivity
  have gap := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => pointwise i j))
  simp only [← mul_sum, sum_sub_distrib] at gap
  change (∑ i, ∑ j, P i j) ≤ _
  linarith

end LatinTail
