module

public import Lemma039.SumStar
public import Lemma039.Bias

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {p : ℕ}

def score (x : ℝ) (s : ZMod p) := folded (arg s + x)
def raw (x y : ℝ) (s t : ZMod p) := |score x s - score y t|
def wave (x : ℝ) (s : ZMod p) := beta (x + arg s)
def single (x : ℝ) (s : ZMod p) := beta (2*(arg s + x))

theorem score_zero (p : ℕ) (x : ℝ) : score x (0 : ZMod p) = folded x := by
  rw [score, arg_zero, zero_add]

theorem raw_zero (p : ℕ) (x y : ℝ) :
    raw x y (0 : ZMod p) 0 = origin x y := by
  rw [raw, score_zero, score_zero, origin]

section Base
variable [NeZero p]

theorem raw_decomp (x y : ℝ) :
    raw (p := p) x y =
      fun s t => ((1/3 : ℝ) + single x s + single y t) -
        2 * (wave (x-y) (s-t) + wave (x+y) (s+t)) := by
  funext s t
  have hm := (Period.refl (x-y)).add (arg_sub s t)
  have hp := (Period.refl (x+y)).add (arg_add s t)
  rw [raw, score, score, fold_identity, single, single, wave, wave, ← hm.beta_eq, ← hp.beta_eq,
    show arg s + x - (arg t + y) = x-y+(arg s - arg t) by ring,
    show arg s + x + (arg t + y) = x+y+(arg s + arg t) by ring]
  ring

theorem wave_sum (p : ℕ) [NeZero p] (x : ℝ) :
    ∑ s : ZMod p, wave x s = beta (p*x)/p := beta_mod p x

theorem wave_zero (p : ℕ) (x : ℝ) : wave x (0 : ZMod p) = beta x := by
  rw [wave, arg_zero, add_zero]

end Base

section Prime
variable [Fact p.Prime]

theorem raw_excess {r : ZMod p} (hr : r ≠ 0) (hm : r ≠ -1) (x y : ℝ) :
    excess r (raw x y) =
      -2 * (excess r (fun s t => wave (x-y) (s-t)) +
        (beta (p*(x+y))/p - p*beta (x+y))) := by
  rw [raw_decomp, excess_sub, excess_add, excess_add,
    excess_fst r (fun _ => 1/3), excess_fst, excess_snd hr, excess_mul, excess_add,
    excess_plus hm, wave_sum, wave_zero]
  ring

/-- No asymptotic remainder is needed. The denominator is the square of the
    exact number of nonzero elements, even when p divides the phase modulus. -/
theorem line_exact {r : ZMod p} (hr : r ≠ 0) (hne : r ≠ 1) (hm : r ≠ -1) (x y : ℝ) :
    (width p)^2 * (lineMean r (raw x y) - squareMean (p := p) (raw x y)) =
      p * kernel x y - kernel (p*x) (p*y) / p := by
  rw [mean_diff (Fact.out : p.Prime).one_lt, raw_excess hr hm, excess_minus hne,
    wave_sum, wave_zero, kernel_eq, kernel_eq, ← mul_sub, ← mul_add]
  ring_nf

theorem one_ne_neg_one {p : ℕ} (hp : 5 ≤ p) : (1 : ZMod p) ≠ -1 := by
  intro h
  have := ZMod.neg_one_eq_one_iff.mp h.symm
  omega

theorem same_base_exact (hp : 5 ≤ p) (x y : ℝ) :
    (width p)^2 * (lineMean (1 : ZMod p) (raw x y) - squareMean (p := p) (raw x y)) =
      p * kernel x y - kernel (p*x) (p*y) / p +
        2 * width p * (beta (p*(x-y))/p - p*beta (x-y)) := by
  rw [mean_diff (Fact.out : p.Prime).one_lt, raw_excess one_ne_zero (one_ne_neg_one hp),
    excess_one, wave_sum, wave_zero, kernel_eq, kernel_eq, ← mul_sub, ← mul_add]
  ring_nf

end Prime
end LatinPhase
end
