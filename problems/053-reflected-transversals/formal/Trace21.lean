import TPPrices
import TMTriple
import EOOne
import EndDebit

/-! The rank bound for residual traces. Columns remain indexed by the original
IDs and are priced at their size on W. No minimality hypothesis is exported. -/
namespace CriticalJoin
open Finset RealPrice Restrict Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]

/-- Two separated ends cost at least 32. Under failure the same deficit would
be strictly below 63/2, with the very same labels, weights and IDs. -/
theorem Terminal.Failure.impossible {I : Finset ι} {F : ι → Finset α}
    {W U : Finset α} {x : ι → ℝ} (h : Terminal.Failure I F W x U) : False := by
  have t := h.traces
  have lower := t.price_nonneg
  have small := (h.tight lower).2.2
  obtain ⟨existsT, splitT⟩ := h.target_inputs lower t.odd_no_triple
  have ends := Restrict.Common.two_sides I F U h.covered h.critical h.unsplit existsT splitT
  have single := h.no_singleton_triple (fun {_} ha => t.point_price ha)
  have large := EndDebit.of_sides t single ends
  have bound := lt_of_le_of_lt (large.trans t.defect_le)
    (mul_lt_mul_of_pos_left small (by norm_num : (0 : ℝ) < 3))
  exact (by norm_num : ¬ (32 : ℝ) < 3 * (21 / 2)) bound

/-- No bound on the size of the label or ID types is required. -/
theorem Greedy.trace21 (I : Finset ι) (F : ι → Finset α) (W : Finset α) (x : ι → ℝ) :
    TraceInput I F W x := by
  by_contra bad
  obtain ⟨_, h⟩ := Terminal.failure_iff.mp bad
  exact h.impossible

end CriticalJoin
