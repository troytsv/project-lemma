module

public import Lemma039.RealCuts

@[expose] public section

/-! Direct finite calculation of the first cosine mode. The spectral
choice of weights is from Ma and Zhang, version 2, Theorem 1. -/

open Finset Real
noncomputable section
namespace LatinFloor

def pitch (n : ℕ) : ℝ := π / n
def wave (n j : ℕ) : ℝ := cos (pitch n * j + pitch n / 2)

variable {n : ℕ}

theorem pitch_mul (hn : 2 ≤ n) : pitch n * n = π := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact div_mul_cancel₀ _ hp.ne'

theorem pitch_angles (hn : 2 ≤ n) :
    0 < pitch n ∧ pitch n < π ∧ 0 < sin (pitch n / 2) ∧ 0 < sin (pitch n) := by
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ht : 0 < pitch n := div_pos pi_pos (by linarith)
  have hl : pitch n < π := div_lt_self pi_pos hp
  exact ⟨ht,hl,sin_pos_of_pos_of_lt_pi (half_pos ht) (by linarith),
    sin_pos_of_pos_of_lt_pi ht hl⟩

theorem cosine_telescope (t b : ℝ) (m : ℕ) :
    2 * sin (t / 2) * (∑ j ∈ range m, cos (t * j + b)) =
      sin (t * m + b - t / 2) - sin (b - t / 2) := by
  induction m with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ,
      show t * ((i:ℝ) + 1) + b - t / 2 = t * i + b + t / 2 by ring,
      sin_add (t * i + b), sin_sub (t * i + b)]
    ring

theorem wave_prefix (n j : ℕ) :
    2 * sin (pitch n / 2) * (∑ i ∈ range j, wave n i) = sin (pitch n * j) := by
  simpa only [add_sub_cancel_right, sub_self, sin_zero, sub_zero, wave] using
    cosine_telescope (pitch n) (pitch n / 2) j

theorem wave_zero (hn : 2 ≤ n) : ∑ i ∈ range n, wave n i = 0 := by
  have h := wave_prefix n n
  rw [pitch_mul hn, sin_pi] at h
  have hs := (pitch_angles hn).2.2.1
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- A full number of cycles, with any offset. -/
theorem doubled_zero (hn : 2 ≤ n) (b : ℝ) :
    ∑ i ∈ range n, cos (2 * (pitch n * i + b)) = 0 := by
  have h := cosine_telescope (2 * pitch n) (2*b) n
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    show 2 * pitch n * (n:ℝ) + 2*b - pitch n = 2*b - pitch n + 2*π by
      rw [mul_assoc, pitch_mul hn]; ring, sin_add_two_pi, sub_self] at h
  have hs := (pitch_angles hn).2.2.2
  have hh := (mul_eq_zero.mp h).resolve_left (by positivity)
  simpa only [mul_add, ← mul_assoc] using hh

theorem wave_norm (hn : 2 ≤ n) : ∑ i ∈ range n, wave n i ^ 2 = (n:ℝ) / 2 := by
  have h := doubled_zero hn (pitch n / 2)
  simp_rw [cos_two_mul, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, mul_one] at h
  unfold wave
  linarith

theorem sine_norm (hn : 2 ≤ n) :
    ∑ i ∈ range n, sin (pitch n * i) ^ 2 = (n:ℝ) / 2 := by
  have h := doubled_zero hn 0
  simp_rw [add_zero, cos_two_mul, cos_sq', sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, mul_one] at h
  linarith

end LatinFloor
end
