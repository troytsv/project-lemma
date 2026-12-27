module

public import Lemma036.Tangent
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Lemma036.PowerBound
public import Mathlib.Data.Rat.Floor

@[expose] public section

open Finset
namespace LatinGrid

def scaleUp (s : ℕ) : ℚ := 1 + 1 / (s:ℚ)

theorem scale_one (s : ℕ) : 1 ≤ scaleUp s := by
  exact le_add_of_nonneg_right (by positivity)

theorem scale_pos (s : ℕ) : 0 < scaleUp s := zero_lt_one.trans_le (scale_one s)

theorem powers_lower {s : ℕ} (hs : 0 < s) (N : ℕ) :
    (2:ℚ)^N ≤ scaleUp s ^ (s * N) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by decide) (rho_pow_lower hs) _

/-- A product estimate using a rational progression with one rounding step per factor. -/
theorem growth {ι : Type} (S : Finset ι) (w : ι → ℚ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (T : ℕ) (ht : ∑ i ∈ S, w i ≤ T) :
    ∏ i ∈ S, (1+w i) ≤ (2:ℚ)^(2*(T+1)) := by
  let d := S.card + 1
  have hd : 0 < d := Nat.succ_pos _
  have hp : 0 < (d:ℚ) := by positivity
  let f (i : ι) := ⌊(d:ℚ) * w i⌋₊ + 1
  have hsum : ∑ i ∈ S, f i ≤ d*(T+1) := by
    apply (Nat.cast_le (α:=ℚ)).mp
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_add T 1, Nat.cast_one]
    calc
      _ ≤ ∑ i ∈ S, ((d:ℚ)*w i + 1) := by
        refine sum_le_sum fun i hi => ?_
        rw [show f i = ⌊(d:ℚ)*w i⌋₊+1 from rfl, Nat.cast_add ⌊(d:ℚ)*w i⌋₊ 1,Nat.cast_one]
        exact add_le_add_left (Nat.floor_le (mul_nonneg hp.le (hw i hi))) _
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
        have : (S.card:ℚ) ≤ d := by exact_mod_cast Nat.le_succ S.card
        linarith only [this,mul_le_mul_of_nonneg_left ht hp.le]
  calc
    _ ≤ ∏ i ∈ S, scaleUp d ^ (f i) := by
      refine prod_le_prod₀ (fun i hi => add_nonneg zero_le_one (hw i hi)) (fun i _ => ?_)
      refine le_trans ?_ (one_add_mul_sub_le_pow (by linarith [scale_one d] :
        -1 ≤ scaleUp d) (f i))
      rw [scaleUp,add_sub_cancel_left,← mul_div_assoc,mul_one]
      refine add_le_add le_rfl ((le_div_iff₀ hp).mpr ?_)
      rw [mul_comm, show f i = ⌊(d:ℚ)*w i⌋₊+1 from rfl, Nat.cast_add ⌊(d:ℚ)*w i⌋₊ 1,Nat.cast_one]
      exact (Nat.lt_floor_add_one ((d:ℚ)*w i)).le
    _ = scaleUp d ^ (∑ i ∈ S, f i) := prod_pow_eq_pow_sum _ _ _
    _ ≤ scaleUp d ^ (d*(T+1)) := pow_le_pow_right₀ (scale_one _) hsum
    _ ≤ _ := by
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (scale_pos d).le _)
        ((rho_pow_bound hd le_rfl).trans (by norm_num)) _

theorem variance_nn {α : Type} [Fintype α] (f : α → ℚ) : 0 ≤ variance f := by
  unfold variance avg
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem power_total_bound {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    {s T : ℕ} (hs : 0 < s) (f : ι → α → ℕ) (hf : ∀ i u, f i u ≤ s)
    (hv : 9*(∑ i, variance (fun u => (f i u:ℚ))) ≤ T*(s:ℚ)^2) :
    powerPair (scaleUp s) (ntotal f) ≤ (2:ℚ)^(2*(T+1)) := by
  rw [total_power_pair]
  let w i := 9 * variance (fun u => (f i u : ℚ)) / (s:ℚ)^2
  have hw (i) : 0 ≤ w i := div_nonneg
    (mul_nonneg (by decide) (variance_nn _)) (sq_nonneg _)
  have hh : ∑ i, w i ≤ T := by
    unfold w
    rw [← sum_divide, ← mul_sum, div_le_iff₀ (by positivity : (0:ℚ) < s^2)]
    exact hv
  refine le_trans ?_ (growth univ w (fun i _ => hw i) T hh)
  apply prod_le_prod₀
  · intro i _
    have hr := scale_pos s
    unfold powerPair avg
    exact div_nonneg (sum_nonneg fun _ _ =>
      div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
  · exact fun i _ => symm_power_moment hs (f i) (hf i)

end LatinGrid
