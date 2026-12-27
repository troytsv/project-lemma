module

public import Lemma036.Decay

@[expose] public section

open Finset
namespace LatinGrid

def width (q s : ℕ) := 262144 * q^2 * s

theorem width_cast (q s : ℕ) :
    (width q s : ℚ) = 262144 * (q:ℚ)^2 * s := by
  unfold width
  push_cast
  rfl

theorem width_pos {q s : ℕ} (hq : 2 ≤ q) (hs : 0 < s) : 0 < width q s := by
  unfold width
  have : 0 < q := by omega
  positivity

/-- Independent row decisions with enough spare capacity in one bin. -/
theorem overload {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    {q s ℓ : ℕ} (hq : 2 ≤ q) (hs : 0 < s) (hl : ℓ ≤ 2*width q s)
    (f : ι → α → ℕ) (hf : ∀ i u, f i u ≤ 1)
    (hm : (∑ i, avg (fun u => (f i u:ℚ))) + 131072 * q * (s:ℚ) ≤ ℓ) :
    odds (fun g => ℓ < ntotal f g) ≤ costBit s := by
  have hq' : 0 < q := by omega
  have hv : 9*(∑ i, variance (fun u => (f i u:ℚ))) ≤ (↑(288*s : ℕ):ℚ)*(↑(128*q : ℕ):ℚ)^2 := by
    have h := sum_le_sum (s:=univ) fun i _ => bit_variance (f i) (hf i)
    have hu : (ℓ:ℚ) ≤ 2 * (width q s:ℚ) := by exact_mod_cast hl
    rw [width_cast] at hu
    push_cast
    linarith only [hm,h,hu,show 0 ≤ (q:ℚ)*s by positivity]
  have hgap : (↑(128*q*(2*(288*s+1)+12*s)+0:ℕ):ℚ) ≤ 131072*q*(s:ℚ) := by
    push_cast
    have h := mul_le_mul_of_nonneg_left (show (1:ℚ) ≤ s by exact_mod_cast hs)
      (Nat.cast_nonneg (α:=ℚ) q)
    linarith only [h, Nat.cast_nonneg (α:=ℚ) q]
  have hu (g : ι → α) (hg : ℓ < ntotal f g) :
      avg (fun g => (ntotal f g:ℚ)) + (↑(128*q*(2*(288*s+1)+12*s)+0:ℕ):ℚ)
        ≤ ntotal f g := by
    rw [total_mean]
    exact ((add_le_add le_rfl hgap).trans hm).trans (by exact_mod_cast hg.le)
  have hd : 0 < 128*q := by positivity
  have h := decay (P:=fun g => ℓ < ntotal f g) hd f
    (fun i u => (hf i u).trans (by omega)) hv (Or.inl hu)
  simpa only [pow_zero,div_one,mul_one,costBit] using h

end LatinGrid
