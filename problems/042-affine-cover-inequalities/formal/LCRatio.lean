import LCIncidence

namespace CriticalJoin.Lines
open Finset RealPrice Greedy
set_option autoImplicit false
universe u v

/-- No sign assumption on the credits of unchosen IDs. A positive maximum
forces a strictly positive payment, even without sign assumptions on V. -/
theorem ratio_payment {ι : Type v} {N : Finset ι} {x g : ι → ℝ} {i : ι} {d V : ℝ}
    (pos : ∀ j ∈ N, 0 < x j) (hi : i ∈ N) (gp : 0 < g i)
    (top : ∀ j ∈ N, g j / x j ≤ g i / x i)
    (small : x i ≤ mass N x) (bound : mass N x ≤ d)
    (pay : d * g i ≤ x i * max 0 V) :
    (∑ j ∈ N, g j) ≤ V := by
  have xi := pos i hi
  have rate : 0 < g i / x i := div_pos gp xi
  have paid : d * (g i / x i) ≤ max 0 V := by
    rw [← mul_div_assoc, div_le_iff₀ xi, mul_comm (max 0 V)]
    exact pay
  have dp := lt_of_lt_of_le xi (small.trans bound)
  have vp : 0 < V := by
    by_contra h
    rw [max_eq_left (le_of_not_gt h)] at paid
    exact (not_lt_of_ge paid) (mul_pos dp rate)
  rw [max_eq_right vp.le] at paid
  calc
    _ ≤ ∑ j ∈ N, g i / x i * x j :=
      sum_le_sum fun j hj => (div_le_iff₀ (pos j hj)).mp (top j hj)
    _ = mass N x * (g i / x i) := by
      change _ = (∑ j ∈ N, x j) * (g i / x i)
      rw [← mul_sum, mul_comm]
    _ ≤ d * (g i / x i) := mul_le_mul_of_nonneg_right bound rate.le
    _ ≤ V := paid

variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x g : ι → ℝ} {A B : ℝ}

/-- A maximum ratio pays for the complete part excluded from the recursion.
The complementary IDs are precisely those different from the pivot whose
traces on W do not meet it. -/
theorem choose_pivot
    (pos : ∀ i ∈ I, 0 < x i)
    (cap : ∀ a ∈ W, (∑ i ∈ I, if a ∈ F i then x i else 0) ≤ 1)
    (pay : ∀ i ∈ I, ((orig F W i : ℝ) - ((orig F W i : ℝ) - 1) * x i) * g i ≤
      x i * max 0 (A * x i + B * (orig F W i : ℝ) - 1))
    (live : ∃ i ∈ I, 0 < g i) :
    ∃ i ∈ I, 0 < g i ∧ (∀ j ∈ I, g j / x j ≤ g i / x i) ∧
      ∃ J ⊂ I, (∀ j ∈ I, j ∈ J ↔ j ≠ i ∧ Disjoint (F i ∩ W) (F j ∩ W)) ∧
        (∑ j ∈ I, g j) ≤ A * x i + B * (orig F W i : ℝ) - 1 + ∑ j ∈ J, g j := by
  classical
  obtain ⟨k, hk, gk⟩ := live
  obtain ⟨i, hi, top⟩ := exists_max_image I (fun j => g j / x j) ⟨k, hk⟩
  have ri : 0 < g i / x i := lt_of_lt_of_le (div_pos gk (pos k hk)) (top k hk)
  have gp : 0 < g i := by simpa using (lt_div_iff₀ (pos i hi)).mp ri
  let J := I.filter fun j => j ≠ i ∧ Disjoint (F i ∩ W) (F j ∩ W)
  have jt : ∀ j ∈ I, j ∈ J ↔ j ≠ i ∧ Disjoint (F i ∩ W) (F j ∩ W) :=
    fun j hj => ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hj, h⟩⟩
  have ji : J ⊆ I := filter_subset _ _
  have mi : i ∉ J := fun h => ((jt i hi).mp h).1 rfl
  let N := I \ J
  have ni : N ⊆ I := sdiff_subset
  have ins : i ∈ N := mem_sdiff.mpr ⟨hi, mi⟩
  have hit : ∀ j ∈ N, j ≠ i → ∃ a ∈ F i ∩ W, a ∈ F j := by
    intro j h ne
    by_contra miss
    apply (mem_sdiff.mp h).2
    apply (jt j (ni h)).mpr
    exact ⟨ne, disjoint_left.mpr fun a hai haj => miss ⟨a, hai, (mem_inter.mp haj).1⟩⟩
  obtain ⟨small, bound⟩ := blocked_mass pos cap ni ins hit
  have saves := ratio_payment (fun j hj => pos j (ni hj)) ins gp
    (fun j hj => top j (ni hj)) small bound (pay i hi)
  refine ⟨i, hi, gp, top, J, ⟨ji, fun h => mi (h hi)⟩, jt, ?_⟩
  exact (sum_sdiff (f := g) ji).symm.le.trans (add_le_add saves le_rfl)

end CriticalJoin.Lines
