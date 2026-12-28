module

public import Lemma039.LatinQuickBase

@[expose] public section

open Finset LatinGrid
namespace LatinQuick

variable {N s : ℕ} [NeZero N]

omit [NeZero N] in
theorem bit_mean (hs : s ≤ N) :
    avg (fun u : Fin N => (bit s u : ℚ)) = (s : ℚ) / N := by
  have hi : (univ.filter (fun u : Fin N => u.val < s)).image Fin.val = range s := by
    ext t
    constructor
    · intro ht
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      exact mem_range.mpr (mem_filter.mp hu).2
    · intro ht
      have h := mem_range.mp ht
      exact mem_image.mpr ⟨⟨t, lt_of_lt_of_le h hs⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have hb (u : Fin N) : (bit s u : ℚ) = if u.val < s then 1 else 0 := by
    by_cases h : u.val < s <;> simp [bit, h]
  simp only [avg, hb, sum_boole, Fintype.card_fin]
  rw [← card_image_of_injective _ Fin.val_injective, hi, card_range]

omit [NeZero N] in
private theorem sample_total (g : Keys N) (f : Fin N → ℚ) :
    ∑ z ∈ sample s g, f z = ∑ z, f z * (bit s (g z) : ℚ) := by
  rw [sample, sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : (g z).val < s <;> simp [bit, h]

theorem sample_mean (hs : s ≤ N) (f : Fin N → ℚ) :
    avg (fun g : Keys N => ∑ z ∈ sample s g, f z) = (s : ℚ) / N * ∑ z, f z := by
  simp_rw [sample_total]
  rw [ave_sum, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [ave_mul, ave_at z (fun u : Fin N => (bit s u : ℚ)), bit_mean hs, mul_comm]

theorem sample_sq (hs : s ≤ N) (f : Fin N → ℚ) :
    avg (fun g : Keys N => (shift s (sample s g) f)^2) ≤ (s : ℚ) / N * ∑ z, (f z)^2 := by
  let b (u : Fin N) := (bit s u : ℚ)
  let X (z u : Fin N) := f z * (b u - avg b)
  have hb : avg b = (s : ℚ) / N := bit_mean hs
  have hX (z : Fin N) (_ : z ∈ univ) : avg (X z) = 0 := by
    unfold X
    rw [ave_mul, center_zero, mul_zero]
  have he (g : Keys N) : shift s (sample s g) f = ∑ z, X z (g z) := by
    rw [shift, sample_total, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    simp only [X, hb, mul_sub]
    simp only [b, mul_comm (f z) ((s : ℚ) / N)]
  have hv : variance b ≤ (s : ℚ) / N := by
    refine le_trans ?_ hb.le
    refine bit_variance (bit s : Fin N → ℕ) ?_
    intro u
    unfold bit
    split <;> simp
  simp_rw [he]
  rw [indep_sq univ X hX, mul_sum]
  apply sum_le_sum
  intro z _
  simp only [X, mul_pow, ave_mul]
  rw [mul_comm ((s : ℚ) / N)]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

end LatinQuick
