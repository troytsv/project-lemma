module

public import Lemma039.LatinRealizeMean

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize
variable {I : Type*} [Fintype I] {k n : ℕ}

def midpointBill (μ : Law I) (f : Fin k → I → Fin n → ℝ) : ℝ :=
  (∑ e ∈ darts n, |(∑ r, observed μ (f r) e.1 e.2) - (k:ℝ)*(n+1)/3|)/2

theorem split_pair (μ : Law I) (f : Fin k → I → Fin n → ℝ)
    (a : Fin k → I × Bool) (e : Fin n × Fin n) (t : ℝ) :
    |(∑ r, gap (realize f a r) e.1 e.2) - t| ≤
      |(∑ r, observed μ (f r) e.1 e.2) - t| +
      |∑ r, (expected μ (f r) e.1 e.2 - observed μ (f r) e.1 e.2)| +
      |∑ r, noise μ (f r) (a r) e| := by
  let x := (∑ r, observed μ (f r) e.1 e.2) - t
  let y := ∑ r, (expected μ (f r) e.1 e.2 - observed μ (f r) e.1 e.2)
  let z := ∑ r, noise μ (f r) (a r) e
  have hx : (∑ r, gap (realize f a r) e.1 e.2) - t = x + y + z := by
    simp only [x,y,z,noise,realize,sum_sub_distrib]
    ring
  rw [hx]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

theorem total_loss (μ : Law I) (f : Fin k → I → Fin n → ℝ)
    (a : Fin k → I × Bool) {L D : ℝ} (hL : 0 ≤ L)
    (ht : ∀ r i x, tieSize (f r i) x ≤ L)
    (h : (∑ e ∈ darts n, |∑ r, noise μ (f r) (a r) e|) ≤
      2*D*Real.sqrt k*(darts n).card) :
    (LatinGrid.raw (realize f a):ℝ) ≤ midpointBill μ f +
      (k:ℝ)*n*L^2/2 + 2*D*Real.sqrt k*(n.choose 2) := by
  have he := (raw_sum (realize f a)).trans_le
    (sum_le_sum (s := darts n) (fun e _ => split_pair μ f a e ((k:ℝ)*(n+1)/3)))
  rw [sum_add_distrib,sum_add_distrib] at he
  have hy := he.trans (add_le_add (add_le_add le_rfl (ties_total μ f hL ht)) h)
  rw [darts_count,Nat.cast_mul,Nat.cast_ofNat] at hy
  rw [midpointBill]
  linarith only [hy]

end LatinRealize
