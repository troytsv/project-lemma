module

public import Lemma039.LatinBTPrimitive
public import Lemma039.LatinBTTransfer

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {m p : ℕ} [NeZero m] [Fact p.Prime]

theorem grid_density (m p : ℕ) [NeZero m] [Fact p.Prime] :
    (m:ℝ)^2*p ≤ 6*((B m:ℝ)*width p) := by
  have hw : (p:ℝ) ≤ 2 * width p := by
    have ht : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    rw [width]
    linarith
  refine (mul_le_mul (b_density m (NeZero.pos m)) hw (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem total_rate (hp : m < p) :
    (m:ℝ)*p * totalSq m p ≤ (12*227^2) * ((m:ℝ)^2*p)^2 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw := width_pos (Fact.out : p.Prime).one_lt
  have hb : 0 < (B m:ℝ) := by exact_mod_cast B_pos (NeZero.pos m)
  have h : (m:ℝ)*p * (2*227^2*m/(B m*width p)) ≤ 12*227^2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [grid_density m p]
  have k := (div_le_iff₀ (by positivity)).mp (gram_bound m p hp)
  refine (mul_le_mul_of_nonneg_left k (show 0 ≤ (m:ℝ)*p by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

variable {E : Type*} [Fintype E] {z : E → H m} {T : Finset (ZMod p)}

theorem symbol_density (hT : Transversal T) (hz : B m ≤ Fintype.card E) :
    (m:ℝ)^2*p ≤ 12 * (symbols E T).card := by
  have h : (B m : ℝ)*width p ≤ 2 * (symbols E T).card := by
    rw [hT.symbol_count]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz)
      (width_pos (Fact.out : p.Prime).one_lt).le
  linarith only [h,grid_density m p]

/-- Uniform rate on the physical labels, retaining every repetition and alias. -/
theorem basic_rate (hp : m < p) (h5 : 5 ≤ p) (hT : Transversal T) (hz : thin z)
    (hc : B m ≤ Fintype.card E) :
    (m:ℝ)*p*basicSq z T ≤ 2^35*((symbols E T).card:ℝ)^3 := by
  let N := ((symbols E T).card:ℝ)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht : (m:ℝ)*p ≤ (p:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.le) hpp.le
  have hdiag : (m:ℝ)*p * (3*N^3/(p:ℝ)^2) ≤ 3*N^3 := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 3*N^3/(p:ℝ)^2)).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hgrid : (m:ℝ)*p*totalSq m p ≤ 12*227^2*(12*N)^2 :=
    (total_rate hp).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (symbol_density hT hc) _) (by norm_num))
  refine (mul_le_mul_of_nonneg_left (transfer hp h5 hT hz)
    (show 0 ≤ (m:ℝ)*p by positivity)).trans ?_
  change (m:ℝ)*p*(3*N^3/(p:ℝ)^2 + 240*N*totalSq m p) ≤ 2^35*N^3
  rw [mul_add]
  linarith only [hdiag, mul_le_mul_of_nonneg_left hgrid hn,
    show (0:ℝ) ≤ N^3 by positivity]

end LatinBetween
end
