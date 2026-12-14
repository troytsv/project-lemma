module

public import Mills018.Completion.TenWeight27
public import Mills018.Completion.Tight27
public import Mills018.Completion.Light27
public import Mills018.Completion.Ranks27
public import Mills018.Completion.Two27

@[expose] public section

open Finset L14
namespace Mills018.Threshold.End27

/-- At mass at least 1320 with capacity 405, the original family
contains a copy of every Barker pattern under a common permutation. -/
theorem real_copy (s : Finset Edge) (w : Edge → ℝ) (hi : Intersecting s)
    (pos : ∀ p ∈ s, 0 < w p) (mass : 1320 ≤ ∑ p ∈ s, w p) (cap : ∀ i, load s w i ≤ 405) :
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ witness, e.finsetCongr p ∈ s := by
  obtain ⟨t,m,st,small,hm,more,hc,tight⟩ := tight_sparse s w hi pos (by linarith : (405:ℝ) < ∑ p ∈ s, w p) cap
  let W := ∑ p ∈ t, m p
  have lo : 1320 ≤ W := mass.trans more
  have top : 9315 ≤ 7*W := by
    by_contra! low
    have noTen := no_ten t m (hi.mono st) (fun p hp => (hm p hp).le) (W := W) rfl lo hc
    let z : Near := ⟨t,m,small,hi.mono st,hm,W,lo,low,rfl,hc,noTen,tight⟩
    obtain ⟨hg,quint⟩ := z.all_three z.eleven
    exact z.no_three z.eleven hg quint
  let c := (23/7 : ℝ) / W
  have wp : 0 < W := by linarith
  have cp : 0 < c := div_pos (by norm_num) wp
  have norm : (∑ p ∈ t, c * m p) = 23/7 := by
    rw [← mul_sum]
    exact div_mul_cancel₀ _ wp.ne'
  have bound (i) : load t (fun p => c * m p) i ≤ 1 := by
    have eq : load t (fun p => c * m p) i = c * load t m i := by
      simp [load,mul_sum,mul_ite]
    rw [eq]
    apply (mul_le_mul_of_nonneg_left (hc i) cp.le).trans
    dsimp only [c]
    rw [div_mul_eq_mul_div,div_le_iff₀ wp]
    linarith
  obtain ⟨e,eq,_⟩ := Mills017.barker_unique t (fun p => c * m p) (hi.mono st)
    (fun p hp => mul_pos cp (hm p hp)) bound norm
  refine ⟨e,fun p hp => st ?_⟩
  rw [eq]
  exact mem_map.mpr ⟨p,hp,rfl⟩

/-- The embedded patterns all have strictly positive original multiplicity. -/
theorem positive_copy {k v : ℕ} (s : Finset Edge) (n : Edge → ℕ)
    (hv : 2 ≤ v) (hi : Intersecting s) (mass : (∑ p ∈ s, n p) = v)
    (cap : ∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k)
    (ratio : 88*k ≤ 27*v) :
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ witness,
      e.finsetCongr p ∈ s ∧ 0 < n (e.finsetCongr p) := by
  classical
  let support := s.filter fun p => 0 < n p
  have sub : support ⊆ s := filter_subset _ _
  have hm : (∑ p ∈ support, n p) = v := by
    rw [← mass]
    apply sum_subset sub
    intro p hp omitted
    exact Nat.eq_zero_of_not_pos (fun pos => omitted (mem_filter.mpr ⟨hp,pos⟩))
  have hc (i : Fin 14) : (∑ p ∈ support, if i ∈ p then n p else 0) ≤ k :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans (cap i)
  let c := (1320:ℝ)/v
  have vp : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have cp : 0 < c := div_pos (by norm_num) vp
  let w := fun p => c*(n p:ℝ)
  have pos (p) (hp : p ∈ support) : 0 < w p :=
    mul_pos cp (by exact_mod_cast (mem_filter.mp hp).2)
  have wm : (∑ p ∈ support, w p) = 1320 := by
    have eq : (∑ p ∈ support, (n p:ℝ)) = v := by exact_mod_cast hm
    simp only [w,← mul_sum,eq]
    exact div_mul_cancel₀ _ vp.ne'
  have capacity (i) : load support w i ≤ 405 := by
    have bound : (∑ p ∈ support, if i ∈ p then (n p:ℝ) else 0) ≤ k := by exact_mod_cast hc i
    have hr : (88:ℝ)*k ≤ 27*v := by exact_mod_cast ratio
    calc
      _ = c*(∑ p ∈ support, if i ∈ p then (n p:ℝ) else 0) := by simp [w,load,mul_sum,mul_ite]
      _ ≤ c*(k:ℝ) := mul_le_mul_of_nonneg_left bound cp.le
      _ ≤ 405 := by
        dsimp [c]
        rw [div_mul_eq_mul_div,div_le_iff₀ vp]
        linarith
  obtain ⟨e,copy⟩ := real_copy support w (hi.mono sub) pos wm.ge capacity
  exact ⟨e,fun p hp => mem_filter.mp (copy p hp)⟩

/-- A physical covering at density at least 88/27 obeys the modular ceiling. -/
theorem near_upper {k v : ℕ} (hv : 2 ≤ v) (cover : Admits k v)
    (ratio : 88*k ≤ 27*v) : v ≤ target k := by
  obtain ⟨s,n,hi,mass,cap⟩ := counts_of_cover hv cover
  obtain ⟨e,copy⟩ := positive_copy s n hv hi mass cap ratio
  have cost := transported_price s n k hi cap e (fun p hp => (copy p hp).1)
  rw [mass] at cost
  exact price_ceiling cost

/-- Starting with the verified lower constructions, the only possible
failure at capacity at least six is the historical order-nineteen case. -/
theorem only_failure {k v : ℕ} (hk : 6 ≤ k) (cover : Admits k v) (bad : target k < v) :
    k = 6 ∧ v = 19 := by
  obtain ⟨eq,he,_⟩ := failure_conditions hk cover bad
  have hv : 2 ≤ v := by omega
  have far : 27*v < 88*k := lt_of_not_ge (fun h => (not_le.mpr bad) (near_upper hv cover h))
  simp only [exceptional,mem_insert,mem_singleton] at he
  rcases he with h|h|h|h|h|h|h|h|h <;> omega

theorem maximum_7 {k : ℕ} (hk : 7 ≤ k) :
    IsGreatest {v : ℕ | Admits k v} (target k) := by
  refine ⟨target_attainable (by omega),fun v cover => le_of_not_gt fun bad => ?_⟩
  have := only_failure (by omega) cover bad
  omega

theorem least_cutoff (five : ¬ Admits 5 16) (six : ¬ Admits 6 19) :
    IsLeast {K : ℕ | ∀ k : ℕ, K ≤ k → IsGreatest {v : ℕ | Admits k v} (target k)} 6 := by
  constructor
  · intro k hk
    refine ⟨target_attainable hk,fun v cover => le_of_not_gt fun bad => ?_⟩
    obtain ⟨rfl,rfl⟩ := only_failure hk cover bad
    exact six cover
  intro K works
  by_contra! low
  exact five ((works 5 (by omega)).1 : Admits 5 (target 5))

theorem maximum_15 : IsGreatest {v : ℕ | Admits 15 v} 48 :=
  maximum_7 (by decide : 7 ≤ 15)

theorem maximum_19 : IsGreatest {v : ℕ | Admits 19 v} 61 :=
  maximum_7 (by decide : 7 ≤ 19)

theorem maximum_23 : IsGreatest {v : ℕ | Admits 23 v} 74 :=
  maximum_7 (by decide : 7 ≤ 23)

theorem maximum_27 : IsGreatest {v : ℕ | Admits 27 v} 87 :=
  maximum_7 (by decide : 7 ≤ 27)

theorem maximum_90 : IsGreatest {v : ℕ | Admits 90 v} 294 :=
  maximum_7 (by decide : 7 ≤ 90)


end Mills018.Threshold.End27
