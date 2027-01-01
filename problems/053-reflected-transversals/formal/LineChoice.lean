import LCSelect
import LCExterior
import LCBill

namespace CriticalJoin.Lines
open Finset RealPrice Greedy Restrict
set_option autoImplicit false
universe u v

/-- A previous exact bound on the same two types turns pointwise credits into
a saving in the original rank bound. Neither sparsity nor a size cap is used. -/
theorem line_choice {α : Type u} {ι : Type v} [DecidableEq α] {A B : ℝ}
    (prior : ∀ {J : Finset ι} {G : ι → Finset α} {U : Finset α} {y : ι → ℝ},
      (∀ j ∈ J, 0 ≤ y j) → ExactLoad J G U y →
      (rank J G U : ℝ) ≤ A * mass J y + B * (U.card : ℝ))
    {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x g : ι → ℝ}
    (pos : ∀ i ∈ I, 0 < x i) (hx : ExactLoad I F W x)
    (pay : ∀ i ∈ I, ((orig F W i : ℝ) - ((orig F W i : ℝ) - 1) * x i) * g i ≤
      x i * max 0 (A * x i + B * (orig F W i : ℝ) - 1)) :
    (rank I F W : ℝ) ≤ A * mass I x + B * (W.card : ℝ) - ∑ i ∈ I, g i := by
  have cap : ∀ a ∈ W, (∑ j ∈ I, if a ∈ F j then x j else 0) ≤ 1 :=
    fun a ha => (hx a ha).le
  obtain ⟨T, sub, _, sep, _, credit⟩ := sorted_choice pos cap pay
  obtain ⟨J, U, ids, hu, exactU, add, cover⟩ := exterior hx sub
  have rest := prior (fun j hj => (pos j ((ids j).mp hj).1).le) exactU
  have rk : (rank I F W : ℝ) ≤ (T.card : ℝ) + (rank J F U : ℝ) := by
    exact_mod_cast cover
  have size := trace_count sep
  rw [← hu] at size
  rw [gain_total] at credit
  rw [← size, ← add]
  linarith only [rk, rest, credit]

end CriticalJoin.Lines
