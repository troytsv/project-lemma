module

public import Lemma039.LatinBTRate

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

private theorem reindex {A : Type*} {s : Finset A} {n : ℕ}
    (e : Fin n ≃ ↥s) (f : A → ℝ) : (∑ i, f (e i).val) = ∑ x ∈ s, f x := by
  exact (Equiv.sum_comp e (fun x => f x.val)).trans (sum_attach s f)

private theorem enum_size {A : Type*} {s : Finset A} {n : ℕ}
    (e : Fin n ≃ ↥s) : s.card = n := by simpa using (Fintype.card_congr e).symm

variable {E : Type*} [Fintype E] {m p k n : ℕ} [NeZero m] {T : Finset (ZMod p)}

/-- The actual input to each quantile map. No permutations have been chosen. -/
def entry (z : E → H m) (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (i : Fin k) (x : Fin n) :=
  score (theta (r i).val.1 (z (c x).val.1)) ((r i).val.2 * (c x).val.2)

def hits (a : Fin k → Fin n → ℝ) (u v w : Fin n) : ℝ :=
  ∑ i, compareHalf (a i u) (a i v) (a i w)

variable [Fact p.Prime] {z : E → H m}

theorem entries_eq (hT : Transversal T) (z : E → H m)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) (u v w : Fin n) :
    hits (entry z r c) u v w =
      k * basic T (label z (c u).val) (label z (c v).val) (label z (c w).val) := by
  have hk : 0 < (k:ℝ) := by
    have ht := hT.positive
    have hb := B_pos (NeZero.pos m)
    rw [← enum_size r, row_count]
    positivity
  rw [basic,rowDataMean,enum_size r,mul_div_cancel₀ _ hk.ne']
  exact reindex r (rawTriple (label z (c u).val) (label z (c v).val) (label z (c w).val))

theorem entries_sq (hT : Transversal T) (z : E → H m)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) :
    (∑ w, ∑ u, ∑ v, (3 * hits (entry z r c) u v w - k)^2)
    = 9 * (k:ℝ)^2 * basicSq z T := by
  let F (w u v : E × ZMod p) :=
    (basic T (label z u) (label z v) (label z w) - 1/3)^2
  have h (u v w : Fin n) : (3 * hits (entry z r c) u v w - k)^2 =
      9 * (k:ℝ)^2 * F (c w).val (c u).val (c v).val := by
    rw [entries_eq hT]
    unfold F
    ring
  simp only [h, ← mul_sum]
  apply congrArg (9 * (k:ℝ)^2 * ·)
  calc
    _ = ∑ w, ∑ u, ∑ v ∈ symbols E T, F (c w).val (c u).val v :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => reindex c _
    _ = ∑ w, ∑ u ∈ symbols E T, ∑ v ∈ symbols E T, F (c w).val u v :=
      sum_congr rfl fun w _ => reindex c (fun u => ∑ v ∈ symbols E T, F (c w).val u v)
    _ = _ := reindex c (fun w => ∑ u ∈ symbols E T, ∑ v ∈ symbols E T, F w u v)

theorem entries_bound (hp : m < p) (h5 : 5 ≤ p) (hT : Transversal T) (hz : thin z)
    (hc : B m ≤ Fintype.card E) (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) :
    (m:ℝ)*p*(∑ w, ∑ u, ∑ v, (3 * hits (entry z r c) u v w - k)^2) ≤
      9*2^35*(k:ℝ)^2*(n:ℝ)^3 := by
  have h := basic_rate hp h5 hT hz hc
  rw [enum_size c] at h
  rw [entries_sq hT]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))]

end LatinBetween
end
