module

public import Latin011.TailSum

@[expose] public section

/-! The absolute deviation on a pair of blocks is bounded by interpolation
between the two adjacent integer offsets. -/
namespace LatinBlocks
def cost (a b s : ℤ) : ℤ := abs (|a+s| + |b+s| - 6)
def kernel (a b : ℤ) (q d : ℚ) : ℚ := abs (|(a:ℚ)*q+d| + |(b:ℚ)*q+d| - 6*q)

private theorem interpolate (a : ℤ) (q d : ℚ) (hd : 0 ≤ d) (hq : d ≤ q) :
    |(a:ℚ)*q+d| = (|a|:ℤ)*(q-d) + (|a+1|:ℤ)*d := by
  have h0 := hd.trans hq
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha, abs_of_nonneg (by omega : 0 ≤ a+1),
      abs_of_nonneg (by positivity)]
    push_cast; ring
  · have hb : a+1 ≤ 0 := by omega
    have hax : (a:ℚ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have hprod := mul_le_mul_of_nonneg_right hax h0
    rw [abs_of_nonpos ha.le,abs_of_nonpos hb,abs_of_nonpos (by linarith)]
    push_cast; ring

theorem envelope (a b : ℤ) (q d : ℚ) (hd : 0 ≤ d) (hq : d ≤ q) :
    kernel a b q d ≤ (cost a b 0:ℚ)*(q-d)+(cost a b 1:ℚ)*d := by
  unfold kernel cost
  rw [interpolate a q d hd hq,interpolate b q d hd hq]
  push_cast
  have e : ((|a|:ℤ):ℚ)*(q-d)+((|a+1|:ℤ):ℚ)*d +
      (((|b|:ℤ):ℚ)*(q-d)+((|b+1|:ℤ):ℚ)*d) - 6*q =
      (((|a|:ℤ):ℚ)+((|b|:ℤ):ℚ)-6)*(q-d) +
      (((|a+1|:ℤ):ℚ)+((|b+1|:ℤ):ℚ)-6)*d := by ring
  push_cast at e
  rw [e]
  apply le_trans (abs_add_le _ _)
  simp [abs_mul,abs_of_nonneg hd,abs_of_nonneg (sub_nonneg.mpr hq)]

theorem kernel_reflect (a b : ℤ) (q d : ℚ) :
    kernel a b q d = kernel (-a) (-b) q (-d) := by
  unfold kernel
  simp only [Int.cast_neg,neg_mul,← neg_add,abs_neg]

end LatinBlocks
