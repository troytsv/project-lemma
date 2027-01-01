import LPCharge

/-!
Iterate the rank bound on indexed finite set systems. The outer induction
advances the coefficients. The inner one removes the points of a paid ID
and starts again with a sparse exact family on the smaller target.
-/
namespace CriticalJoin.Lines
open Finset Greedy Restrict
open RealPrice (mass)
set_option autoImplicit false
universe u v

private theorem advance {α : Type u} {ι : Type v} [DecidableEq α]
    {r : ℕ} (hr : 5 ≤ r)
    (prior : ∀ {J : Finset ι} {G : ι → Finset α} {U : Finset α} {y : ι → ℝ},
      (∀ j ∈ J, 0 ≤ y j) → ExactLoad J G U y →
      (rank J G U : ℝ) ≤ a (r-1) * mass J y + b (r-1) * (U.card : ℝ))
    {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}
    (nn : ∀ i ∈ I, 0 ≤ x i) (hx : ExactLoad I F W x) :
    (rank I F W : ℝ) ≤ a r * mass I x + b r * (W.card : ℝ) := by
  classical
  induction W using Finset.strongInductionOn generalizing I x with
  | _ W ih =>
    obtain ⟨J, y, sub, _, pos, live, _, size, unit, _, _, cheap, _, cap, _⟩ :=
      sparse_exact nn hx
    have lift : (rank I F W : ℝ) ≤ (rank J F W : ℝ) := Nat.cast_le.mpr (rank_lift21 sub unit)
    suffices bound : (rank J F W : ℝ) ≤ a r * mass J y + b r * (W.card : ℝ) by
      exact (lift.trans bound).trans
        (add_le_add (mul_le_mul_of_nonneg_left cheap (a_pos (by omega : 4 ≤ r)).le) le_rfl)
    by_cases paid : ∃ i ∈ J, 1 ≤ a r * y i + b r * (orig F W i : ℝ)
    · obtain ⟨i, hi, pay⟩ := paid
      obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (F i ∩ W).card from live i hi)
      obtain ⟨hf, hw⟩ := mem_inter.mp hp
      have smaller : W \ F i ⊂ W := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hw)).2 hf⟩
      obtain ⟨rest, step, budget⟩ := paid_delete unit hi pay
      have nonneg : ∀ j ∈ J.erase i, 0 ≤ y j :=
        fun j hj => (pos j (mem_erase.mp hj).2).le
      have induced := ih (W \ F i) smaller nonneg rest
      exact step.trans ((add_le_add le_rfl induced).trans budget)
    · have small : ∀ i ∈ J, a r * y i + b r * (orig F W i : ℝ) ≤ 1 :=
        fun i hi => le_of_not_gt (fun h => paid ⟨i, hi, h.le⟩)
      have extra : 0 ≤ C r * ((W.card : ℝ) - (J.card : ℝ)) :=
        mul_nonneg (C_pos (by omega : 4 ≤ r)).le (sub_nonneg.mpr (Nat.cast_le.mpr size))
      exact (le_add_of_nonneg_right extra).trans (step_surplus hr prior pos unit live cap small)

/-- Exact point loads. No positivity, size or support restriction beyond
nonnegative mass on the finite pool of IDs is required. -/
theorem exact_line {α : Type u} {ι : Type v} [DecidableEq α]
    {r : ℕ} (hr : 4 ≤ r)
    {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}
    (nn : ∀ i ∈ I, 0 ≤ x i) (hx : ExactLoad I F W x) :
    (rank I F W : ℝ) ≤ a r * mass I x + b r * (W.card : ℝ) := by
  induction r generalizing I F W x with
  | zero => omega
  | succ n ih =>
    by_cases start : n+1 = 4
    · rw [start, a_four, b_four]
      have base := rank21 nn (fun p hp => (hx p hp).ge)
      linarith only [base]
    · refine advance (by omega : 5 ≤ n+1) ?_ nn hx
      intro J G U y hnn unit
      exact ih (by omega) hnn unit

/-- A closed threshold also admits the surplus. The displayed difference
is nonnegative on a sparse support, where |I| ≤ |W|. -/
theorem line_surplus {α : Type u} {ι : Type v} [DecidableEq α]
    {r : ℕ} (hr : 5 ≤ r)
    {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}
    (pos : ∀ i ∈ I, 0 < x i) (hx : ExactLoad I F W x)
    (live : ∀ i ∈ I, 0 < orig F W i)
    (small : ∀ i ∈ I, a r * x i + b r * (orig F W i : ℝ) ≤ 1) :
    (rank I F W : ℝ) + C r * ((W.card : ℝ) - (I.card : ℝ)) ≤
      a r * mass I x + b r * (W.card : ℝ) := by
  have cap : ∀ i ∈ I, x i ≤ 1 := by
    intro i hi
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (F i ∩ W).card from live i hi)
    obtain ⟨hf, hw⟩ := mem_inter.mp hp
    calc
      x i = (if p ∈ F i then x i else 0) := (ite_eq_left hf).symm
      _ ≤ ∑ j ∈ I, if p ∈ F j then x j else 0 := by
        refine single_le_sum (f := fun j => if p ∈ F j then x j else 0) ?_ hi
        intro j hj
        split
        · exact (pos j hj).le
        · exact le_rfl
      _ = 1 := hx p hw
  refine step_surplus hr ?_ pos hx live cap small
  intro J G U y hnn unit
  exact exact_line (by omega : 4 ≤ r-1) hnn unit

/-- The unrestricted line on the original IDs. Loads may exceed one.
Different IDs may specify the same set, and the sets may extend outside W. -/
theorem rank_line {α : Type u} {ι : Type v} [DecidableEq α]
    {r : ℕ} (hr : 4 ≤ r)
    {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}
    (nn : ∀ i ∈ I, 0 ≤ x i)
    (load : ∀ p ∈ W, 1 ≤ ∑ i ∈ I, if p ∈ F i then x i else 0) :
    (rank I F W : ℝ) ≤ a r * mass I x + b r * (W.card : ℝ) := by
  obtain ⟨J, G, y, _, good, unit, cheap, lift⟩ := exactify nn load
  calc
    _ ≤ (rank J G W : ℝ) := Nat.cast_le.mpr lift
    _ ≤ a r * mass J y + b r * (W.card : ℝ) :=
      exact_line hr (fun j hj => (good j hj).1.le) unit
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left cheap (a_pos hr).le) le_rfl

end CriticalJoin.Lines
