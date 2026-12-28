module

public import Lemma039.LatinOrderedFinite

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinOrdered

/-- The threshold depends only on the label type, the modulus and the
    tolerance. One rational law works before the transversal is specified.
    The draw and tie order can then depend on both enumerations. -/
theorem small (E : Type*) [Fintype E] [Nonempty E] [DecidableEq E] (m : ℕ) [NeZero m]
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p →
    cutoff E ≤ width p ∧
    ∀ τ : E → E, Function.Involutive τ → ∀ z : E → H m, (∀ a, z (τ a) = -z a) →
    ∃ μ : Law (E × Bool), ExactWeights μ ∧
      Estimates p τ z μ (maps p τ) (near E p) (bill E p) (LatinDisc.rate p (LatinLaw.bound E)) ∧
      ∀ T : Finset (ZMod p), Transversal T →
        |midBill μ z (maps p τ) T - LatinLaw.aliasPrice z| < η ∧
        |midBill μ z (maps p τ) T - LatinLaw.aliasPrice z * (1-1/width p)| ≤
          ((rows m T).card:ℝ)/2 * LatinPhase.allowance p (symbols E T).card
            (near E p) (bill E p) (LatinDisc.rate p (LatinLaw.bound E)) ∧
        ∀ k n : ℕ, ∀ (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)),
          Produces μ τ z r c η := by
  obtain ⟨N,h5,prev⟩ := LatinLaw.small E m hη
  refine ⟨max N ⌈cutoff E + 1⌉₊, h5.trans (le_max_left _ _), ?_⟩
  intro p _ hp
  obtain ⟨hN,hc⟩ := max_le_iff.mp hp
  have large : cutoff E ≤ width p :=
    le_sub_iff_add_le.mpr ((Nat.le_ceil _).trans (by exact_mod_cast hc))
  refine ⟨large, ?_⟩
  intro τ ht z neg
  obtain ⟨μ,rat,h,allT⟩ := prev p hN τ ht z neg
  refine ⟨μ,rat,h,?_⟩
  intro T hT
  have hj := allT T hT
  exact ⟨hj,LatinLaw.centered h ht (h5.trans hN) hT,
    fun _ _ r c => finite ht large z neg μ hT r c hj⟩

end LatinOrdered
end
