module

public import Lemma039.LatinShortOrdered
public import Lemma039.LatinGrowthColumns

@[expose] public section

open Finset LatinPhase LatinCalibration LatinRef
noncomputable section
namespace LatinActual

/-- The rescaled slope cancels the shrinkage of the old midpoint error.
The deleted fraction contributes with a favorable sign, even at zero. -/
private theorem slack_le {N n s : ℕ} {ρ L A W : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hρ : 0 ≤ ρ) :
    W + 2*(ρ*((N:ℝ)/n))*LatinShort.slack N n s L A ≤
      W + 2*ρ*A + ρ + 2*(ρ*((N:ℝ)/n))*L := by
  have cancel : (N:ℝ)/n * ((n:ℝ)/N) = 1 := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      div_self (by positivity : (N:ℝ) ≠ 0)]
  unfold LatinShort.slack
  calc
    _ ≤ W + 2*(ρ*((N:ℝ)/n))*(L + (n:ℝ)/N*A) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (sub_le_self _ (by positivity)) le_rfl) (by positivity))
    _ = W + 2*ρ*((N:ℝ)/n * ((n:ℝ)/N))*A + 2*(ρ*((N:ℝ)/n))*L := by ring
    _ ≤ _ := by
      rw [cancel, mul_one]
      exact add_le_add (le_add_of_nonneg_right hρ) le_rfl

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {τ : E → E}
  {m p k N n q : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}
  {D : Finset (Fin N)}

theorem room (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k N)
    (order : Ordered z (fun i => maps p τ (draw i)) r c P)
    (e : LatinShort.Enum D n) (hn : 0 < n) (hk : 0 < k)
    (pref : LatinShort.Prefix P D (LatinGrowth.prefixPrice p (N-n):ℝ))
    (col : LatinGrowth.ColumnInput m p k N n q E) :
    ∃ R : LatinRectangle.Rectangle k n,
      LatinRepair.Good (LatinShort.shrink P e) R (LatinGrowth.varianceScale n)
        (LatinGrid.width q (LatinGrowth.step p)) := by
  have hN : 0 < N := by
    have := LatinShort.sizes e
    omega
  have hs : 0 ≤ LatinGrowth.slope m p E := by
    unfold LatinGrowth.slope rate
    exact mul_nonneg (by positivity) (slope_nonneg p (standard ht))
  have hv : 0 < LatinGrowth.varianceScale n := by
    have h := hk.trans_le col.variance.1
    exact Nat.pos_of_ne_zero fun hz => by rw [hz] at h; norm_num at h
  refine LatinShort.ordered_repair ht hp z neg hT r c draw P order e hn hk pref ?_ ?_
    col.q_two col.h_pos col.room col.chances hv col.variance.1
  · have hd := col.density
    rw [LatinGrowth.scaled, mul_div_assoc] at hd
    exact hd
  · refine le_trans ?_ col.allowance
    rw [LatinGrowth.slackAfter, LatinGrowth.slack, LatinGrowth.scaled, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (slack_le hn hN hs) (by norm_num)

end LatinActual
end
