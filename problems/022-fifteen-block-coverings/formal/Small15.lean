import Physical15

open Finset
namespace Stars15.Model

variable (z : Model)

/-- With little deficit, a tight star has at most four petals. Four petals
force both a repeated site and at least four units of deficit. -/
private theorem small_star (tight : ∀ x, load z.s z.w x = 24)
    (small : z.D z.F ≤ 53/8) (x : Site) :
    deg z.F x ≤ 4 ∧ (deg z.F x = 4 → 1 ≤ lost z.F x ∧ 4 ≤ z.D (star z.F x)) := by
  let A := star z.F x
  let d := z.D A
  have hd : d ≤ 53/8 := (z.local_le x).trans small
  have pay : z.repeatCost A + z.highCost A ≤ 3*d := z.pay _ (filter_subset _ _)
  have costs : (10-d) * (lost z.F x : ℝ) ≤ z.repeatCost A ∧
      10 * (lost z.F x : ℝ) ≤ z.repeatCost A + 3*d :=
    z.local_repeat x z.deficit (show d ≤ 10 by linarith only [hd])
  have cap : (lost z.F x : ℝ) < 4 := by
    linarith only [costs.2, pay, hd, z.high_nonneg A]
  have cap' : lost z.F x < 4 := by exact_mod_cast cap
  have load_eq : load z.G z.w x = 24 - 5 * (deg z.F x : ℝ) + d := by
    rw [z.high_load,slack,tight,sub_self,sub_zero]
  have use_high (n : ℕ) (h : n + 10 + lost z.F x ≤ 3 * deg z.F x) :
      (10-d) * (lost z.F x : ℝ) + n * load z.G z.w x ≤ 3*d := by
    exact (add_le_add costs.1 (z.high_lower x n h)).trans pay
  have slots := z.min_lost x
  constructor
  · by_contra! more
    have five : deg z.F x = 5 := by omega
    rw [five] at load_eq
    norm_num at load_eq
    obtain l | l | l : lost z.F x = 1 ∨ lost z.F x = 2 ∨ lost z.F x = 3 := by omega
    · have h := use_high 4 (by omega)
      norm_num [l] at h
      linarith only [load_eq,h]
    · have h := use_high 3 (by omega)
      norm_num [l] at h
      linarith only [load_eq,h,hd]
    · have h := use_high 2 (by omega)
      norm_num [l] at h
      linarith only [load_eq,h,hd]
  · intro four
    rw [four] at load_eq
    norm_num at load_eq
    have pos : 1 ≤ lost z.F x := by
      by_contra! bad
      have h := use_high 2 (by omega)
      norm_num [show lost z.F x = 0 by omega] at h
      linarith only [load_eq,h,hd]
    refine ⟨pos,?_⟩
    change 4 ≤ d
    by_cases l : lost z.F x = 1
    · have h := use_high 1 (by omega)
      norm_num [l] at h
      linarith only [load_eq,h]
    · have lo : (2 : ℝ) ≤ lost z.F x := by exact_mod_cast (show 2 ≤ lost z.F x by omega)
      have lower := mul_le_mul_of_nonneg_left lo (show 0 ≤ 10-d by linarith only [hd])
      linarith only [lower,costs.1,pay,z.high_nonneg A]

private theorem total_star_deficit :
    (∑ x, z.D (star z.F x)) = 4 * z.D z.F := by
  simp only [D,star,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p hp
  have h : p.card = 4 := (mem_filter.mp hp).2
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,h]
  norm_num

/-- Eleven fours would need more degree-four sites than the deficit and
the number of repeated contacts together allow. -/
theorem small_eleven (t : z.F.card = 11) (tight : ∀ x, load z.s z.w x = 24)
    (small : z.D z.F ≤ 53/8) : False := by
  let B : Finset Site := univ.filter fun x => deg z.F x = 4
  have ha : ∀ p ∈ z.F, p.card = 4 := fun _ hp => (mem_filter.mp hp).2
  have hi : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  have stars := z.small_star tight small
  have atB (x : Site) (hx : x ∈ B) := (stars x).2 (mem_filter.mp hx).2
  have budget : 4 * (B.card : ℝ) ≤ 4 * z.D z.F := by
    calc
      _ = ∑ _x ∈ B, (4 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, z.D (star z.F x) := sum_le_sum fun x hx => (atB x hx).2
      _ ≤ ∑ x, z.D (star z.F x) := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ B)
        intro x _ _
        exact sum_nonneg fun p hp => z.deficit p (mem_filter.mp hp).1
      _ = _ := z.total_star_deficit
  have bound : B.card < 7 := by
    exact_mod_cast (show (B.card : ℝ) < 7 by linarith only [budget,small])
  have losses : B.card ≤ ∑ x, lost z.F x := by
    calc
      _ = ∑ _x ∈ B, 1 := by simp
      _ ≤ ∑ x ∈ B, lost z.F x := sum_le_sum fun x hx => (atB x hx).1
      _ ≤ _ := sum_le_sum_of_subset (subset_univ B)
  have point (x : Site) (_ : x ∈ univ) :
      deg z.F x * deg z.F x ≤ 3 * deg z.F x + (if deg z.F x = 4 then 4 else 0) := by
    have h := (stars x).1
    generalize deg z.F x = n at h ⊢
    interval_cases n <;> decide
  have moments := sum_le_sum point
  rw [ordered_eq _ ha hi,sum_add_distrib,← mul_sum,sum_deg _ ha,
    ← sum_filter,sum_const,smul_eq_mul,t] at moments
  have contacts := sum_lost _ ha
  unfold B at bound losses
  omega

end Stars15.Model
