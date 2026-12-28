module

public import Lemma039.Stack
public import Lemma039.CorePhase

@[expose] public section

open Finset
noncomputable section
namespace LatinGrowth

variable {k N : ℕ}

/-- Rows in which the position of label z lies strictly between those of x and y. -/
def betweenCount (P : LatinGrid.Layout k N) (x y z : Fin N) : ℕ :=
  (univ.filter (fun i : Fin k =>
    (P i x < P i z ∧ P i z < P i y) ∨
    (P i y < P i z ∧ P i z < P i x))).card

/-- Center after casting. A deleted endpoint has zero coordinate. -/
def c3 (P : LatinGrid.Layout k N) (x y z : Fin N) : ℝ :=
  if z = x ∨ z = y then 0 else 3 * (betweenCount P x y z : ℝ) - (k : ℝ)

def energy (P : LatinGrid.Layout k N) : ℝ :=
  ∑ x : Fin N, ∑ y : Fin N, if x < y then ∑ z : Fin N, c3 P x y z ^ 2 else 0

/-- Unnormalized sum of squared deviations over ordered distinct label triples. -/
def orderedDeviation (P : LatinGrid.Layout k N) : ℝ :=
  ∑ x : Fin N, ∑ y : Fin N, if x = y then 0 else
    ∑ z : Fin N, if z = x ∨ z = y then 0 else
      ((betweenCount P x y z : ℝ) / k - 1 / 3) ^ 2

theorem c3_swap (P : LatinGrid.Layout k N) (x y z : Fin N) :
    c3 P x y z = c3 P y x z := by
  have h : betweenCount P x y z = betweenCount P y x z := by
    unfold betweenCount
    apply congrArg Finset.card
    ext i
    rw [mem_filter, mem_filter]
    exact and_congr Iff.rfl or_comm
  have e : (z = x ∨ z = y) ↔ (z = y ∨ z = x) := or_comm
  simp only [c3, h, e]

theorem energy_twice (P : LatinGrid.Layout k N) :
    2 * energy P = ∑ x : Fin N, ∑ y : Fin N,
      if x = y then 0 else ∑ z : Fin N, c3 P x y z ^ 2 := by
  let f (u v : Fin N) := ∑ z : Fin N, c3 P u v z ^ 2
  have hs (u v : Fin N) : f u v = f v u :=
    sum_congr rfl fun z _ => congrArg (fun t : ℝ => t ^ 2) (c3_swap P u v z)
  have h (u v : Fin N) : (if u = v then 0 else f u v) =
      (if u < v then f u v else 0) + (if v < u then f v u else 0) := by
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_ge h.le, hs u v]
  change 2 * (∑ x, ∑ y, if x < y then f x y else 0) =
    ∑ x, ∑ y, if x = y then 0 else f x y
  simp_rw [h, sum_add_distrib]
  rw [sum_comm (f := fun u v : Fin N => if v < u then f v u else 0), two_mul]

private theorem scaled_square (v t : ℝ) (ht : t ≠ 0) :
    9 * t ^ 2 * (v / t - 1 / 3) ^ 2 = (3 * v - t) ^ 2 := by
  calc
    _ = (3 * (v / t * t) - t) ^ 2 := by ring
    _ = _ := by rw [div_mul_cancel₀ _ ht]

/-- Ordered endpoints count twice. The square uses the height of the same layout. -/
theorem energy_ordered (P : LatinGrid.Layout k N) (hk : 0 < k) :
    9 * (k : ℝ) ^ 2 * orderedDeviation P = 2 * energy P := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [energy_twice, orderedDeviation, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · simp only [ite_eq_left hxy, mul_zero]
  rw [ite_eq_right hxy, ite_eq_right hxy, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z = x ∨ z = y
  · simp [c3, hz]
  rw [c3, ite_eq_right hz, ite_eq_right hz]
  exact scaled_square _ _ hk'

def signedRow : LatinGrid.Layout 1 3 := fun _ => Equiv.refl _

/-- The smallest layout with a distinct triple distinguishes signed and truncated centering. -/
theorem signed_readback :
    c3 signedRow 0 1 2 = -1 ∧ c3 signedRow 0 2 1 = 2 ∧ c3 signedRow 0 1 0 = 0 := by
  have hn : betweenCount signedRow 0 1 2 = 0 := by decide
  have hp : betweenCount signedRow 0 2 1 = 1 := by decide
  have e : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1) := by decide
  have f : ¬ ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2) := by decide
  constructor
  · rw [c3, ite_eq_right e, hn]
    norm_num
  constructor
  · rw [c3, ite_eq_right f, hp]
    norm_num
  · simp [c3]

end LatinGrowth
end
