module

public import Lemma039.LatinBTComparison

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {k n : ℕ}

def changedSq (a : Fin k → Fin n → ℝ) (P : Fin k → Equiv.Perm (Fin n)) :=
  ∑ w, ∑ u, (badCount a P u w)^2

def distinctSq (h : Fin n → Fin n → Fin n → ℝ) (k : ℕ) :=
  ∑ w, ∑ u, ∑ v, if u ≠ v ∧ u ≠ w ∧ v ≠ w then (3*h u v w - k)^2 else 0

theorem drop_repetitions (h : Fin n → Fin n → Fin n → ℝ) (k : ℕ) :
    distinctSq h k ≤ ∑ w, ∑ u, ∑ v, (3*h u v w - k)^2 := by
  refine sum_le_sum fun w _ => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem triple_from_pairs (a : Fin k → Fin n → ℝ) (P : Fin k → Equiv.Perm (Fin n)) :
    distinctSq (strictHits P) k ≤
      2*(∑ w, ∑ u, ∑ v, (3*hits a u v w - k)^2) + 72*n*changedSq a P := by
  refine (drop_repetitions _ _).trans
    ((sum_le_sum (fun w _ => sum_le_sum (fun u _ =>
      sum_le_sum (fun v _ => hits_square a P u v w)))).trans_eq ?_)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    ← mul_sum, changedSq]
  ring

private theorem sampling_cost {n : ℕ} (hn : 3 ≤ n) :
    (n:ℝ)^3 ≤ 8 * ((n:ℝ)*(n-1)*(n-2)) := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have e : 0 ≤ (n:ℝ)-1 := by linarith
  have a : (n:ℝ) ≤ 2*(n-1) := by linarith
  have b : (n:ℝ) ≤ 4*(n-2) := by linarith
  have H := mul_le_mul_of_nonneg_left
    (mul_le_mul a b (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg n)
  linarith only [H]

variable {E : Type*} [Fintype E] {m p : ℕ} [NeZero m] [Fact p.Prime]
  {T : Finset (ZMod p)} {z : E → H m}

/-- Distinct symbols with half credit for ties. This uses no comparison-error hypothesis. -/
theorem basic_distinct (hp : m < p) (h5 : 5 ≤ p) (hT : Transversal T) (hz : thin z)
    (hc : B m ≤ Fintype.card E) (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (hn : 3 ≤ n) :
    (m:ℝ)*p*distinctSq (hits (entry z r c)) k ≤
      9*2^38*(k:ℝ)^2*n*(n-1)*(n-2) := by
  refine (mul_le_mul_of_nonneg_left (drop_repetitions _ _)
    (show 0 ≤ (m:ℝ)*p by positivity)).trans ((entries_bound hp h5 hT hz hc r c).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (sampling_cost hn) (sq_nonneg (k:ℝ))]

/-- A sufficient comparison-error budget. The rank argument must still supply hbad. -/
theorem strict_of_changed (hp : m < p) (h5 : 5 ≤ p) (hT : Transversal T) (hz : thin z)
    (hc : B m ≤ Fintype.card E) (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (hn : 3 ≤ n) (P : Fin k → Equiv.Perm (Fin n))
    (hbad : (m:ℝ)*p*changedSq (entry z r c) P ≤ 2^32*(k:ℝ)^2*(n:ℝ)^2) :
    (m:ℝ)*p*distinctSq (strictHits P) k ≤
      9*2^40*(k:ℝ)^2*n*(n-1)*(n-2) := by
  refine (mul_le_mul_of_nonneg_left (triple_from_pairs (entry z r c) P)
    (show 0 ≤ (m:ℝ)*p by positivity)).trans ?_
  have h := entries_bound hp h5 hT hz hc r c
  have hcost := mul_le_mul_of_nonneg_left (sampling_cost hn) (sq_nonneg (k:ℝ))
  linarith only [h, mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg n),
    hcost, show 0 ≤ (k:ℝ)^2*(n:ℝ)^3 by positivity]

end LatinBetween
end
