module

public import Lemma040.C16Lower

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/- One point above the ordinary target, the first price fails. Checking
   27 consecutive capacities suffices because +27 shifts the numerator
   of (4k-v)/3 by 15 and the first price difference by zero. -/
private def testPrice (k : Nat) : Bool :=
  let v := ordinary k + 1
  decide (v ≤ 4*k ∧ 15*k + 12*((4*k-v)/3) < 5*v)

private theorem base_prices :
    (List.range 27).all (fun i => testPrice (i+3)) = true := by decide +kernel

private theorem ordinary_price (k : Nat) (hk : 3 ≤ k) :
    ordinary k + 1 ≤ 4*k ∧
    15*k + 12*((4*k-(ordinary k+1))/3) < 5*(ordinary k+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases base : k < 30
    · have ok := List.all_eq_true.mp base_prices (k-3) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel hk] at ok
      exact of_decide_eq_true ok
    · have hl : 3 ≤ k - 27 := by omega
      have old := ih (k-27) (by omega) hl
      have step := ordinary_step _ hl
      rw [Nat.sub_add_cancel (show 27 ≤ k by omega)] at step
      omega

theorem fail_price {k v : Nat} (hk : 3 ≤ k) (hv : v = predicted k + 1) :
    v ≤ 4*k ∧ 15*k + 12*((4*k-v)/3) < 5*v := by
  subst v
  by_cases ex : k = 13
  · subst k
    decide +kernel
  · have h : predicted k = ordinary k := by simp only [predicted, ordinary, ex, ↓reduceIte]
    rw [h]
    exact ordinary_price k hk

/-- The six cases strictly below the geometric threshold. -/
abbrev Below (k v : Nat) : Prop :=
  (k = 3 ∧ v = 10) ∨ (k = 8 ∧ v = 27) ∨ (k = 12 ∧ v = 41) ∨
  (k = 19 ∧ v = 65) ∨ (k = 24 ∧ v = 82) ∨ (k = 40 ∧ v = 137)

/-- At the threshold itself none of the three capacities is a multiple of 21. -/
abbrev AtCut (k v : Nat) : Prop :=
  (k = 7 ∧ v = 24) ∨ (k = 14 ∧ v = 48) ∨ (k = 35 ∧ v = 120)

private def testEdge (k : Nat) : Bool :=
  let v := predicted k + 1
  decide (3 ≤ k → 7*v ≤ 24*k →
    (¬ (21 ∣ k)) ∧ (7*v = 24*k → AtCut k v) ∧ (7*v < 24*k → Below k v))

private theorem edges :
    (List.range 50).all testEdge = true := by decide +kernel

/-- Below or on the cut, strict failure of the price gives 31k - 9v ≤ 7
    and hence k ≤ 49. Keep equality separate. -/
theorem edge_cases {k v : Nat} (hk : 3 ≤ k) (hv : v = predicted k + 1)
    (h : 7*v ≤ 24*k) :
    (¬ (21 ∣ k)) ∧ (7*v = 24*k → AtCut k v) ∧ (7*v < 24*k → Below k v) := by
  have hp := fail_price hk hv
  have bound : k < 50 := by omega
  subst v
  have ok := List.all_eq_true.mp edges k (List.mem_range.mpr bound)
  unfold testEdge at ok
  exact of_decide_eq_true ok hk h

/-- At high density, three times the second price would imply the first.
    The exceptional disjunct is excluded only after checking equality. -/
theorem cut {k v : Nat} (hk : 3 ≤ k) (hv : v = predicted k + 1)
    (geom : 7*v ≥ 24*k →
      5*v ≤ 15*k+12*((4*k-v)/3) ∨ 4*v ≤ 13*k+4*((4*k-v)/3) ∨
      (7*v = 24*k ∧ 21 ∣ k)) : Below k v := by
  by_cases high : 7*v ≥ 24*k
  · have hp := fail_price hk hv
    rcases geom high with first | second | ⟨eq, div⟩
    · omega
    · omega
    · exact ((edge_cases hk hv eq.le).1 div).elim
  · exact (edge_cases hk hv (by omega)).2.2 (by omega)

end Capacity16
