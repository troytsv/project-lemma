module

public import Lemma039.Ideal

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

def distanceTarget (k n : ℕ) : ℚ := k * ((n:ℚ)+1)/3

def tierGap (p q : Route m) := ∑ j : ZMod m, |(tier p j:ℚ) - tier q j|

def idealDistance (n : ℕ) (p q : Route m) : ℚ := n / (m:ℚ) * tierGap p q

theorem will_close (x y : ZMod m) :
    |(|(will x:ℚ) - will y| - |fold x - fold y|)| ≤ 1 := by
  refine le_trans (abs_abs_sub_abs_le _ _) ?_
  apply abs_le.mpr
  constructor <;> linarith [will_error x, will_error y]

theorem tier_close (p q : Route m) : |tierGap p q - foldSum p q| ≤ m := by
  unfold tierGap foldSum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : ZMod m, (1:ℚ) := sum_le_sum fun j _ => will_close (point p j) (point q j)
    _ = _ := by simp [ZMod.card]

theorem ideal_pointwise (n : ℕ) (p q : Route m) :
    |idealDistance n p q - distanceTarget m n| ≤
    (n / (m:ℚ)) * |foldSum p q - (m:ℚ)^2/3| + n + m / 3 := by
  have hm := NeZero.pos m
  let a := n / (m:ℚ)
  have ha : 0 ≤ a := by unfold a; positivity
  have e : a * (m:ℚ) = n := div_mul_cancel₀ _ (by positivity)
  have e₂ : a * ((m:ℚ)^2 / 3) = (m:ℚ)*n/3 := by
    rw [show (m:ℚ)^2 / 3 = m*(m/3:ℚ) by ring, ← mul_assoc,e]
    ring
  have h := abs_le.mp (tier_close p q)
  have ht := mul_le_mul_of_nonneg_left h.1 ha
  have hb := mul_le_mul_of_nonneg_left h.2 ha
  have hp := mul_le_mul_of_nonneg_left (le_abs_self (foldSum p q - (m:ℚ)^2/3)) ha
  have hn := mul_le_mul_of_nonneg_left (neg_le_abs (foldSum p q - (m:ℚ)^2/3)) ha
  change |a * tierGap p q - distanceTarget m n| ≤ a * _ + _ + _
  unfold distanceTarget
  apply abs_le.mpr
  constructor <;> linarith only [ht,hb,hp,hn,e,e₂,Nat.cast_nonneg (α:=ℚ) m]

theorem ideal_condition {n : ℕ} (hm : sigma m ≤ 4) (hmn : m ≤ n) (p : Route m) :
    avg (fun q : Route m => |idealDistance n p q - distanceTarget m n|) ≤ 24*n := by
  refine le_trans (ave_mono (ideal_pointwise n p)) ?_
  rw [ave_add,ave_const,ave_add,ave_const,ave_mul]
  have hp := NeZero.pos m
  have hone : (1:ℚ) ≤ m := by exact_mod_cast hp
  have hs : (m:ℚ) ≤ n := by exact_mod_cast hmn
  have hf : avg (fun q : Route m => |foldSum p q - (m:ℚ)^2/3|) ≤ 68*m/3 := by
    linarith only [fold_expected hm p,hone]
  have h := mul_le_mul_of_nonneg_left hf (show 0 ≤ n / (m:ℚ) by positivity)
  have e : n / (m:ℚ) * (68*m/3) = 68*n/3 := by field_simp
  linarith only [h,e,hs]

end LatinGrid
