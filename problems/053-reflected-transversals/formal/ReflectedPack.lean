import LineProof

/-! Indexed residual step for reflection, on the target U throughout. -/
namespace Reflected
open Finset CriticalJoin
open CriticalJoin.Greedy CriticalJoin.Lines CriticalJoin.Restrict
open RealPrice (mass)
set_option autoImplicit false
universe u v

variable {X : Type u} {D : Type v} [DecidableEq X] {A H : Finset D} {G : D → Finset X}
  {U : Finset X} {x : D → ℝ} {d : ℕ}

/-- Choose among H only. The auxiliary coefficients make each selected
ID pay d²-d+2 against two units of credit at every ID of H. -/
private theorem pack
    (nn : ∀ i ∈ A, 0 ≤ x i) (unit : ExactLoad A G U x) (sub : H ⊆ A)
    (heavy : ∀ i ∈ H, (G i ∩ U).card = d ∧ ((d : ℝ) + 1) * x i = 2) :
    ∃ T ⊆ H, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (G i ∩ U) (G j ∩ U)) ∧
      2 * H.card + d * T.card ≤ (d * d + 2) * T.card := by
  have pos : ∀ i ∈ H, 0 < x i := by
    intro i hi
    refine lt_of_le_of_ne (nn i (sub hi)) ?_
    intro zero
    have hx := (heavy i hi).2
    rw [← zero, mul_zero] at hx
    norm_num at hx
  have cap : ∀ p ∈ U, (∑ i ∈ H, if p ∈ G i then x i else 0) ≤ 1 := by
    intro p hp
    refine le_trans ?_ (unit p hp).le
    apply sum_le_sum_of_subset_of_nonneg sub
    intro i hi _
    split
    · exact nn i hi
    · exact le_rfl
  have bill (i : D) (hi : i ∈ H) :
      3 * ((d : ℝ) + 1) / 2 * x i + ((d : ℝ) - 1) * (orig G U i : ℝ) - 1 =
        (d : ℝ) * d + 2 - d := by
    rw [orig, (heavy i hi).1]
    calc
      _ = 3 / 2 * (((d : ℝ) + 1) * x i) + ((d : ℝ) - 1) * d - 1 := by ring
      _ = _ := by rw [(heavy i hi).2]; ring
  obtain ⟨T, th, _, sep, _, credit⟩ :=
    sorted_choice (A := 3 * ((d : ℝ) + 1) / 2) (B := (d : ℝ) - 1)
      (g := fun _ => 2) pos cap (by
        intro i hi
        rw [bill i hi, orig, (heavy i hi).1]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (pos i hi).le)
        have eq : x i * ((d : ℝ) * d + 2 - d) =
            (d : ℝ) * (((d : ℝ) + 1) * x i) - 2 * ((d : ℝ) - 1) * x i := by ring
        rw [eq, (heavy i hi).2]
        exact le_of_eq (by ring))
  refine ⟨T, th, sep, ?_⟩
  have cost :
      (∑ i ∈ T, (3 * ((d : ℝ) + 1) / 2 * x i + ((d : ℝ) - 1) * (orig G U i : ℝ) - 1)) =
        ∑ _i ∈ T, ((d : ℝ) * d + 2 - d) :=
    sum_congr rfl fun i hi => bill i (th hi)
  rw [cost, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_sub] at credit
  rw [Nat.mul_comm 2 H.card, Nat.mul_comm d T.card, Nat.mul_comm (d * d + 2) T.card]
  exact_mod_cast (le_sub_iff_add_le.mp credit)

/-- Charge actual weights and actual trace sizes. Remove only the selected
IDs from A, regardless of which other IDs met them in the choice step. -/
theorem residual (hd : 4 ≤ d)
    (nn : ∀ i ∈ A, 0 ≤ x i) (unit : ExactLoad A G U x)
    (total : ((d : ℝ) + 1) * (∑ i ∈ A, x i) = (A.card : ℝ))
    (sub : H ⊆ A)
    (heavy : ∀ i ∈ H, (G i ∩ U).card = d ∧ ((d : ℝ) + 1) * x i = 2) :
    ∃ T ⊆ H, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (G i ∩ U) (G j ∩ U)) ∧
      2 * H.card + d * T.card ≤ (d * d + 2) * T.card ∧
      ((d : ℝ) + 1) * (rank A G U : ℝ) +
        (2 * a d + ((d : ℝ) + 1) * b d * d - ((d : ℝ) + 1)) * T.card ≤
        a d * A.card + ((d : ℝ) + 1) * b d * U.card := by
  obtain ⟨T, th, sep, count⟩ := pack nn unit sub heavy
  refine ⟨T, th, sep, count, ?_⟩
  obtain ⟨J, V, ids, hv, extLoad, splitMass, liftRank⟩ :=
    exterior unit (Subset.trans th sub)
  have nnJ : ∀ i ∈ J, 0 ≤ x i := fun i hi => nn i ((ids i).mp hi).1
  have rest := exact_line hd nnJ extLoad
  have rankStep : (rank A G U : ℝ) ≤ (T.card : ℝ) + (rank J G V : ℝ) := by
    exact_mod_cast liftRank
  have removed : ((d : ℝ) + 1) * mass T x = (T.card : ℝ) * 2 := by
    unfold mass
    rw [mul_sum]
    calc
      _ = ∑ _i ∈ T, (2 : ℝ) := sum_congr rfl fun i hi => (heavy i (th hi)).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have balance : ((d : ℝ) + 1) * mass J x + (T.card : ℝ) * 2 = (A.card : ℝ) := by
    rw [← removed, ← mul_add, splitMass]
    exact total
  have volume : (∑ i ∈ T, (orig G U i : ℝ)) = (T.card : ℝ) * d := by
    calc
      _ = ∑ _i ∈ T, (d : ℝ) := by
        refine sum_congr rfl ?_
        intro i hi
        rw [orig, (heavy i (th hi)).1]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have points := trace_count sep
  rw [← hv, volume] at points
  have paid := rankStep.trans (add_le_add le_rfl rest)
  have nonneg : 0 ≤ (d : ℝ) + 1 := add_nonneg (Nat.cast_nonneg d) zero_le_one
  calc
    _ ≤ ((d : ℝ) + 1) * ((T.card : ℝ) + (a d * mass J x + b d * (V.card : ℝ))) +
        (2 * a d + ((d : ℝ) + 1) * b d * d - ((d : ℝ) + 1)) * T.card :=
      add_le_add (mul_le_mul_of_nonneg_left paid nonneg) le_rfl
    _ = a d * (((d : ℝ) + 1) * mass J x + (T.card : ℝ) * 2) +
        ((d : ℝ) + 1) * b d * ((V.card : ℝ) + (T.card : ℝ) * d) := by ring
    _ = _ := by rw [balance, points]

/-- All counts use IDs and all degrees are traced onto U. -/
theorem incidence (hd : 4 ≤ d)
    (rows : ∀ p ∈ U, (A.filter fun i => p ∈ G i).card = d + 1)
    (cap : ∀ i ∈ A, (G i ∩ U).card ≤ d) :
    (d + 1) * U.card ≤ (d - 1) * A.card + (A.filter fun i => (G i ∩ U).card = d).card := by
  calc
    _ = ∑ _p ∈ U, (d + 1) := by
      rw [sum_const, nsmul_eq_mul]
      exact Nat.mul_comm _ _
    _ = ∑ p ∈ U, ∑ i ∈ A, if p ∈ G i then (1 : ℕ) else 0 := by
      refine sum_congr rfl ?_
      intro p hp
      rw [← sum_filter, ← card_eq_sum_ones, rows p hp]
    _ = ∑ i ∈ A, (G i ∩ U).card := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i _
      have trace : U.filter (fun p => p ∈ G i) = G i ∩ U := by
        ext p
        simp only [mem_filter, mem_inter, and_comm]
      rw [← sum_filter, ← card_eq_sum_ones, trace]
    _ ≤ ∑ i ∈ A, ((d - 1) + if (G i ∩ U).card = d then 1 else 0) := by
      refine sum_le_sum ?_
      intro i hi
      have hi' := cap i hi
      split <;> omega
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← card_eq_sum_ones, sum_const, nsmul_eq_mul]
      exact congrArg (· + (A.filter fun i => (G i ∩ U).card = d).card) (Nat.mul_comm _ _)

end Reflected
