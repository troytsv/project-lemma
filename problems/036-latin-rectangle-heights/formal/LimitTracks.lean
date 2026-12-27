import LimitEntries

open LatinGrid LatinFloor Real Filter
open scoped Topology
noncomputable section
namespace LatinLimit

/-- Minimize over displayed permutation rows without testing the columns. -/
def rowsValue (k n : ℕ) : ℝ :=
  sInf (Set.range (fun L : Fin k → Equiv.Perm (Fin n) => (entry_score L : ℝ)/(n:ℝ)^3))

/-- The width need only be positive. The inverse rows give the positions. -/
theorem entries_floor {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (L : Fin k → Equiv.Perm (Fin n)) :
    constant k - k/(n:ℝ) ≤ (entry_score L:ℝ)/(n:ℝ)^3 := by
  apply sub_le_iff_le_add.mpr
  exact (arbitrary_infimum hk).1 ⟨n,hn,fun i => (L i).symm,rfl⟩

theorem rows_best (k n : ℕ) :
    ∃ B : Fin k → Equiv.Perm (Fin n),
      (∀ L : Fin k → Equiv.Perm (Fin n), entry_score B ≤ entry_score L) ∧
      (entry_score B:ℝ)/(n:ℝ)^3 = rowsValue k n := by
  classical
  obtain ⟨B,_,hB⟩ := Finset.exists_min_image Finset.univ (entry_score (k:=k) (n:=n))
    ⟨fun _ => Equiv.refl _, Finset.mem_univ _⟩
  have h (L : Fin k → Equiv.Perm (Fin n)) := hB L (Finset.mem_univ L)
  refine ⟨B,h,?_⟩
  have least : IsLeast (Set.range (fun L : Fin k → Equiv.Perm (Fin n) =>
      (entry_score L:ℝ)/(n:ℝ)^3)) ((entry_score B:ℝ)/(n:ℝ)^3) := by
    refine ⟨⟨B,rfl⟩,?_⟩
    rintro _ ⟨L,rfl⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast h L) (by positivity)
  exact least.csInf_eq.symm

theorem row_comparison {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    constant k - k/(n:ℝ) ≤ rowsValue k n ∧
    rowsValue k n ≤ value k n ∧ value k n ≤ constant k + error k n := by
  obtain ⟨B,hB,eB⟩ := rows_best k n
  obtain ⟨R,_,_,eR⟩ := best_entries hk hkn
  refine ⟨?_,?_,(sandwich hk hkn).2⟩
  · rw [← eB]
    exact entries_floor hk (by omega) B
  · rw [← eB,← eR]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hB R) (by positivity)

/-- Both ends of the finite comparison tend to zero after centering.
The decomposition is valid also at zero under Lean's total division. -/
theorem moving_decay (K : ℕ → ℕ)
    (h : Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (K n:ℝ)/n) atTop (𝓝 0) ∧
    Tendsto (fun n => error (K n) n) atTop (𝓝 0) := by
  have small : Tendsto (fun n => (K n:ℝ)/n) atTop (𝓝 0) := by
    have t := h.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def,div_div,← sq,Real.sq_sqrt (Nat.cast_nonneg _)] using t
  refine ⟨small,?_⟩
  have e : (fun n => error (K n) n) =
      fun n => (K n:ℝ)/√(n:ℝ)/2 + (2*((K n:ℝ)/√(n:ℝ))^2 + 2*((K n:ℝ)/n)) := by
    funext n
    unfold error
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← div_div, div_right_comm]
    ring
  rw [e]
  have upper := (h.div_const 2).add (((h.pow 2).const_mul 2).add (small.const_mul 2))
  simpa only [zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using upper

/-- At any eventually admissible height o(√n), both minima follow the
fixed-height constant evaluated at the current height. -/
theorem moving_height (K : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n)
    (h : Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => value (K n) n - constant (K n)) atTop (𝓝 0) ∧
    Tendsto (fun n => rowsValue (K n) n - constant (K n)) atTop (𝓝 0) := by
  obtain ⟨small,upper⟩ := moving_decay K h
  have lower := small.neg
  rw [neg_zero] at lower
  have follows (u : ℕ → ℝ)
      (hu : ∀ᶠ n in atTop, constant (K n) - (K n:ℝ)/n ≤ u n ∧
        u n ≤ constant (K n) + error (K n) n) :
      Tendsto (fun n => u n - constant (K n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
      (hu.mono fun n p => by linarith only [p.1])
      (hu.mono fun n p => by linarith only [p.2])
  have both := hk.mono fun _ p => row_comparison p.1 p.2
  exact ⟨follows (fun n => value (K n) n) (both.mono fun _ p =>
    ⟨p.1.trans p.2.1,p.2.2⟩), follows (fun n => rowsValue (K n) n)
    (both.mono fun _ p => ⟨p.1,p.2.1.trans p.2.2⟩)⟩

/-- Dropping the width correction fails already on two identical rows 01. -/
theorem uncorrected_fails : rowsValue 2 2 < constant 2 := by
  let L : Fin 2 → Equiv.Perm (Fin 2) := fun _ => Equiv.refl _
  have hL : entry_score L = 0 := by
    have h : threeN L = 0 := by decide
    have h' := three_cast L
    rw [h] at h'
    change raw L = 0
    norm_num at h'
    linarith only [h']
  obtain ⟨B,hB,eB⟩ := rows_best 2 2
  have hb : (entry_score B:ℝ) ≤ 0 :=
    by exact_mod_cast (hB L).trans hL.le
  rw [← eB]
  exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hb (by positivity))
    (lt_of_lt_of_le (by positivity) (lower_constant (by decide : 2 ≤ 2)))

end LatinLimit
end
