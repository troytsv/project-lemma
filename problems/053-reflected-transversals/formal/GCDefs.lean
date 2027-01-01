import CCRestriction
import PriceDefs

/-! Every column keeps its original ID, weight and size on W.
Only the subset of still uncovered labels changes. -/
namespace CriticalJoin.Greedy
open Finset RealPrice Restrict
set_option autoImplicit false
universe u v

/-- The only scalar facts used by the choice algorithm. -/
def Scalar : Prop :=
  ∀ (s : ℕ) (z : ℝ), Valid s z →
    0 ≤ rate s z ∧ 2 < C s z ∧
    (0 < rate s z → (s : ℝ) * (1 - z) * rate s z = B s z - 21 + 19 * (s : ℝ) / 4)

variable {α : Type u} {ι : Type v} [DecidableEq α]

def orig (F : ι → Finset α) (W : Finset α) (i : ι) : ℕ := (F i ∩ W).card

def ExactLoad (I : Finset ι) (F : ι → Finset α) (W : Finset α) (x : ι → ℝ) : Prop :=
  ∀ a ∈ W, (∑ i ∈ I, if a ∈ F i then x i else 0) = 1

/-- Complete input for the residual trace estimate, including the empty case. -/
def Traces (I : Finset ι) (F : ι → Finset α) (W : Finset α) (x : ι → ℝ)
    (U : Finset α) : Prop :=
  U ⊆ W ∧ active I F U ⊆ I ∧
  (∀ a ∈ U, (active I F U).filter (fun i => a ∈ F i) = I.filter (fun i => a ∈ F i)) ∧
  ExactLoad (active I F U) F U x ∧ Covered (active I F U) F U ∧
  ∀ i ∈ active I F U, Valid (orig F W i) (x i) ∧
    1 ≤ (F i ∩ U).card ∧ (F i ∩ U).card ≤ orig F W i ∧ (F i ∩ U).card ≤ 3

/-- Quantitative output of (3) and the actual residual on the original IDs. -/
def Outcome (I : Finset ι) (F : ι → Finset α) (W : Finset α) (x : ι → ℝ)
    (T : Finset ι) (U : Finset α) : Prop :=
  T ⊆ I ∧ U = W \ T.biUnion F ∧ Disjoint T (active I F U) ∧ Traces I F W x U ∧
  rank I F W ≤ T.card + rank (active I F U) F U ∧
  21 * (T.card : ℝ) + 19 * (U.card : ℝ) / 4 + cost (active I F U) (orig F W) x
    ≤ 19 * (W.card : ℝ) / 4 + ∑ i ∈ I, B (orig F W i) (x i) ∧
  19 * (W.card : ℝ) / 4 + ∑ i ∈ I, B (orig F W i) (x i)
    ≤ 20 * mass I x + 4 * (W.card : ℝ)

/-- This step leaves the residual trace estimate as an explicit input. -/
def TraceInput (I : Finset ι) (F : ι → Finset α) (W : Finset α) (x : ι → ℝ) : Prop :=
  ∀ U, Traces I F W x U →
    21 * (rank (active I F U) F U : ℝ) ≤
      19 * (U.card : ℝ) / 4 + cost (active I F U) (orig F W) x

end CriticalJoin.Greedy
