import GCDefs
import PriceScalar
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CriticalJoin.Greedy
open Finset RealPrice
set_option autoImplicit false

universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}

/-- Count labelled incidences before any deletion, retaining separate indices
even when their columns coincide. -/
theorem incidence_sum (hx : ExactLoad I F W x) :
    (∑ i ∈ I, (orig F W i : ℝ) * x i) = (W.card : ℝ) := by
  calc
    _ = ∑ a ∈ W, ∑ i ∈ I, if a ∈ F i then x i else 0 := by
      rw [Finset.sum_comm]
      simp only [orig, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, inter_comm W]
    _ = ∑ _a ∈ W, (1 : ℝ) := Finset.sum_congr rfl (fun a ha => hx a ha)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The initial budget uses only exact loads and the support bound. -/
theorem initial_bill (hx : ExactLoad I F W x) (hn : I.card ≤ W.card) :
    19 * (W.card : ℝ) / 4 + ∑ i ∈ I, B (orig F W i) (x i) ≤
      20 * mass I x + 4 * (W.card : ℝ) := by
  have hb : (∑ i ∈ I, B (orig F W i) (x i)) =
      (I.card : ℝ) * 2 + (20 * mass I x - 11 / 4 * (W.card : ℝ)) := by
    calc
      _ = ∑ i ∈ I, (2 + (20 * x i - 11 / 4 * ((orig F W i : ℝ) * x i))) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold B
        ring
      _ = _ := by
        unfold mass
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, incidence_sum hx]
  have hc : (I.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hn
  linarith only [hb, hc]

end CriticalJoin.Greedy
