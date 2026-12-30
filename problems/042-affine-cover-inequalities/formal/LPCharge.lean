import Original21
import LineScalar
import LineChoice

/-!
The iteration uses the incidence count on precisely the positive retained IDs.
A paid column is removed only by its own ID, regardless of any duplicate sets.
-/
namespace CriticalJoin.Lines
open Finset Greedy Restrict
open RealPrice (mass)
set_option autoImplicit false
universe u v

variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}

/-- The point equations, summed once per covered point. -/
theorem line_incidence (hx : ExactLoad I F W x) :
    (∑ i ∈ I, (orig F W i : ℝ) * x i) = (W.card : ℝ) := by
  unfold orig
  rw [← incidence_count I F W x]
  calc
    _ = ∑ _a ∈ W, (1 : ℝ) := by
      refine sum_congr rfl ?_
      intro p hp
      rw [sum_filter]
      exact hx p hp
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

noncomputable def credit (r s : ℕ) (z : ℝ) : ℝ :=
  D r * ((s : ℝ) - ((r : ℝ)-1)) * z + C r * ((s : ℝ)*z - 1)

/-- The constant term is counted once per ID in the chosen pool. In particular
one must use the sparse pool here, without padding its complement by zero. -/
theorem credit_total (r : ℕ) (hx : ExactLoad I F W x) :
    (∑ i ∈ I, credit r (orig F W i) (x i)) =
      D r * ((W.card : ℝ) - ((r : ℝ)-1) * mass I x) +
      C r * ((W.card : ℝ) - (I.card : ℝ)) := by
  calc
    _ = ∑ i ∈ I, (D r * ((orig F W i : ℝ) * x i - ((r : ℝ)-1) * x i) +
                    C r * ((orig F W i : ℝ) * x i - 1)) := by
      refine sum_congr rfl ?_
      intro i _
      rw [credit, mul_assoc, sub_mul]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
        ← mul_sum, line_incidence hx, sum_const, nsmul_eq_mul, mul_one]
      rfl

/-- One ID reaches the threshold. Keep every other ID for the residual
problem and pay the unit cost from the actual mass and point differences. -/
theorem paid_delete [DecidableEq ι] {i : ι} {A B : ℝ}
    (hx : ExactLoad I F W x) (hi : i ∈ I)
    (pay : 1 ≤ A * x i + B * (orig F W i : ℝ)) :
    ExactLoad (I.erase i) F (W \ F i) x ∧
    (rank I F W : ℝ) ≤ 1 + (rank (I.erase i) F (W \ F i) : ℝ) ∧
    1 + (A * mass (I.erase i) x + B * ((W \ F i).card : ℝ)) ≤
      A * mass I x + B * (W.card : ℝ) := by
  obtain ⟨J, U, ids, hu, ex, _, rks⟩ :=
    exterior hx (show ({i} : Finset ι) ⊆ I from singleton_subset_iff.mpr hi)
  have er : J = I.erase i := by
    ext j
    rw [ids, mem_erase, mem_singleton, and_comm]
  have single : ({i} : Finset ι).biUnion F = F i := by
    ext p
    simp
  rw [single] at hu
  subst J
  subst U
  refine ⟨ex, ?_, ?_⟩
  · rw [card_singleton] at rks
    exact_mod_cast rks
  · have remove : mass (I.erase i) x + x i = mass I x := sum_erase_add I x hi
    have split : ((W \ F i).card : ℝ) + (orig F W i : ℝ) = (W.card : ℝ) := by
      unfold orig
      rw [inter_comm]
      exact_mod_cast card_sdiff_add_card_inter W (F i)
    rw [← remove, ← split]
    linarith only [pay]

/-- At or below the payment threshold the disjoint choice gives an extra
saving whenever the number of positive IDs is below the number of points. -/
theorem step_surplus {r : ℕ} (hr : 5 ≤ r)
    (prior : ∀ {J : Finset ι} {G : ι → Finset α} {U : Finset α} {y : ι → ℝ},
      (∀ j ∈ J, 0 ≤ y j) → ExactLoad J G U y →
      (rank J G U : ℝ) ≤ a (r-1) * mass J y + b (r-1) * (U.card : ℝ))
    (pos : ∀ i ∈ I, 0 < x i) (hx : ExactLoad I F W x)
    (live : ∀ i ∈ I, 0 < orig F W i) (cap : ∀ i ∈ I, x i ≤ 1)
    (small : ∀ i ∈ I, a r * x i + b r * (orig F W i : ℝ) ≤ 1) :
    (rank I F W : ℝ) + C r * ((W.card : ℝ) - (I.card : ℝ)) ≤
      a r * mass I x + b r * (W.card : ℝ) := by
  have saved := line_choice (g := fun i => credit r (orig F W i) (x i))
    prior pos hx (fun i hi => scalar_closed hr (live i hi) (pos i hi) (cap i hi) (small i hi))
  rw [credit_total r hx] at saved
  linarith only [saved, line_gap hr (mass I x) (W.card : ℝ)]

end CriticalJoin.Lines
