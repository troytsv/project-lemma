module

public import Lemma039.RatePhysical

@[expose] public section

/-! These are finite inputs. Neither asks for a Latin rectangle or an
asymptotic score. A single law and the original ordered sample suffice. -/
open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinBridge
variable {m : ℕ} [NeZero m] {S : Finset (H m)} {p : ℕ} [Fact p.Prime]

def Sample (hs : Stable Neg.neg S) (μ : Law (Copies S × Bool))
    (T : Finset (ZMod p)) {k n : ℕ} (r : Fin k ≃ ↥(rows m T))
    (c : Fin n ≃ ↥(symbols (Copies S) T)) : Prop :=
  ∃ (draw : Fin k → Copies S × Bool) (P : LatinGrid.Layout k n),
    LatinRef.Ordered (forgetCopy S) (fun i => maps p (copyNeg hs) (draw i)) r c P ∧
    (LatinGrid.raw P:ℝ) ≤ (n:ℝ)^3 * midBill μ (forgetCopy S) (maps p (copyNeg hs)) T +
      drawing (Copies S) k n

def LawAt (hs : Stable Neg.neg S) (p : ℕ) [Fact p.Prime] (K : ℝ)
    (μ : Law (Copies S × Bool)) : Prop :=
  Estimates p (copyNeg hs) (forgetCopy S) μ (maps p (copyNeg hs))
    (near (Copies S) p) (bill (Copies S) p) (LatinDisc.rate p K)

/-- Weak joint interface for one choice of copies. K and the starting field
are fixed independently of the eventual tolerance. No universality over
rational laws, enumerations or transversals is required. -/
def Paired (hs : Stable Neg.neg S) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime],
    P₀ ≤ p → 5 ≤ p → cutoff (Copies S) ≤ width p →
    ∃ μ : Law (Copies S × Bool), LawAt hs p K μ ∧
      ∃ T : Finset (ZMod p), Transversal T ∧
      ∃ (r : Fin (rows m T).card ≃ ↥(rows m T))
        (c : Fin (symbols (Copies S) T).card ≃ ↥(symbols (Copies S) T)), Sample hs μ T r c

/-- Separate finite law and realization interfaces, specialized only to copies.
Use of rational weights is confined to their connection. -/
def LawInput (hs : Stable Neg.neg S) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime],
    P₀ ≤ p → 5 ≤ p → cutoff (Copies S) ≤ width p →
    ∃ μ : Law (Copies S × Bool), ExactWeights μ ∧ LawAt hs p K μ

def DrawInput (hs : Stable Neg.neg S) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → cutoff (Copies S) ≤ width p →
    ∀ μ : Law (Copies S × Bool), ExactWeights μ →
    ∀ T : Finset (ZMod p), Transversal T →
    ∀ (r : Fin (rows m T).card ≃ ↥(rows m T))
      (c : Fin (symbols (Copies S) T).card ≃ ↥(symbols (Copies S) T)), Sample hs μ T r c

theorem pair_inputs (hs : Stable Neg.neg S) (law : LawInput hs) (draw : DrawInput hs) :
    Paired hs := by
  obtain ⟨K,hK,N,h⟩ := law
  refine ⟨K,hK,N,fun p _ hp h5 hc => ?_⟩
  obtain ⟨μ,hμ,hfit⟩ := h p hp h5 hc
  obtain ⟨T,hT⟩ := exists_transversal h5
  let r : Fin (rows m T).card ≃ ↥(rows m T) := Fintype.equivOfCardEq (by simp)
  let c : Fin (symbols (Copies S) T).card ≃ ↥(symbols (Copies S) T) :=
    Fintype.equivOfCardEq (by simp)
  exact ⟨μ,hfit,T,hT,r,c,draw p h5 hc μ hμ T hT r c⟩

end LatinBridge
end
