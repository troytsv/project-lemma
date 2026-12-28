module

public import Lemma039.LatinRealizeBill

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize
variable {I : Type*} [Fintype I] {k n : ℕ}

/-- A single outcome, with a single positive-weight key and a single bit in each row. -/
theorem one_array (μ : Law I) (f : Fin k → I → Fin n → ℝ) (Z : Fin k → Fin n → ℝ)
    {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (ht : ∀ r i x, tieSize (f r i) x ≤ L)
    (hz : Tight f Z D) :
    ∃ P : LatinGrid.Layout k n,
      (∃ a : Fin k → I × Bool, (∀ r, 0 < μ.w (a r).1) ∧ P = realize f a) ∧
      (∀ r x, |((P r x).val:ℝ)+1/2-Z r x| ≤ D) ∧
      (LatinGrid.raw P:ℝ) ≤ midpointBill μ f +
        (k:ℝ)*n*L^2/2 + 2*D*Real.sqrt k*(n.choose 2) := by
  obtain ⟨a,ha,h⟩ := select_rows μ f Z hD hz
  exact ⟨realize f a, ⟨a,ha,rfl⟩,stays hz a,total_loss μ f a hL ht h⟩

end LatinRealize
