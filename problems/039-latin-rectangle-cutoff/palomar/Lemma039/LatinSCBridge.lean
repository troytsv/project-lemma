module

public import Lemma039.LatinSCReal

@[expose] public section

open Finset LatinPhase LatinCalibration LatinBetween
noncomputable section
namespace LatinStrict

variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E] {τ : E → E}
  {m p n k : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {z : E → H m}

private theorem bring_out {A : Type*} (S : Finset A) (f : A → Fin n → Fin n → ℝ) :
    (∑ w, ∑ u, ∑ b ∈ S, f b u w) = ∑ b ∈ S, ∑ w, ∑ u, f b u w := by
  calc
    _ = ∑ w, ∑ b ∈ S, ∑ u, f b u w := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- (H′), for all ordered pairs sampled with replacement, diagonal included. -/
theorem changed (ht : Function.Involutive τ) (large : cutoff E ≤ width p)
    (hT : Transversal T) (hz : thin z) (hc : B m ≤ Fintype.card E)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) (draw : Fin k → E × Bool)
    (P : Fin k → Equiv.Perm (Fin n))
    (order : LatinRef.Ordered z (fun i => maps p τ (draw i)) r c P) :
    (m:ℝ)*p*changedSq (entry z r c) P ≤ 2^32*(k:ℝ)^2*(n:ℝ)^2 := by
  have cap := sizes large hc
  have kr : k = B m*T.card := (card_read r).symm.trans (row_count m T)
  let f (b : H m) (u w : Fin n) := (LatinStrict.bill T τ z b (c u).val (c w).val)^2
  calc
    _ ≤ (m:ℝ)*p*(∑ w, ∑ u, (B m:ℝ) * ∑ b ∈ L m, f b u w) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => sum_le_sum fun u _ =>
        pair_faults ht large cap hT r c draw P order u w) (by positivity)
    _ = (B m:ℝ)*(∑ b ∈ L m, (m:ℝ)*p*(∑ w, ∑ u, f b u w)) := by
      simp only [← mul_sum,bring_out (L m) f]
      ring
    _ ≤ (B m:ℝ)*(∑ _b ∈ L m, 2^32*(n:ℝ)^2*(T.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ hb => read_sq cap hT hz hb τ c)
        (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_L,kr,Nat.cast_mul]; ring

/-- Actual strict middle ranks on the calibrated, sorted rows. All tied keys
    may be ordered arbitrarily, with no assumption about a draw law. -/
theorem strict_calibrated (ht : Function.Involutive τ) (large : cutoff E ≤ width p)
    (hT : Transversal T) (hz : thin z) (hc : B m ≤ Fintype.card E)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) (draw : Fin k → E × Bool)
    (P : Fin k → Equiv.Perm (Fin n))
    (order : LatinRef.Ordered z (fun i => maps p τ (draw i)) r c P) :
    (m:ℝ)*p*distinctSq (strictHits P) k ≤
      9*2^40*(k:ℝ)^2*n*(n-1)*(n-2) := by
  have cap := sizes large hc
  have hp := cap.prime_size
  have hn : 3 ≤ n := by
    have hc' := Fintype.card_pos (α := E)
    have hcard := hT.card
    rw [← card_read c,symbol_count]
    exact (show 3 ≤ T.card by omega).trans (Nat.le_mul_of_pos_left _ hc')
  exact strict_of_changed cap.smaller (by omega) hT hz hc r c hn P
    (changed ht large hT hz hc r c draw P order)

end LatinStrict
end
