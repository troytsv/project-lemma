module

public import Lemma036.LimitReal

@[expose] public section

open LatinGrid LatinRectangle Real Filter
open scoped Topology
noncomputable section
namespace LatinLimit
variable {k n : ℕ}

/-- Take the infimum only after adding back the parent-width correction. -/
def candidates (k : ℕ) : Set ℝ :=
  {x | ∃ n : ℕ, k ≤ n ∧ value k n + k/(n:ℝ) = x}

def constant (k : ℕ) : ℝ := sInf (candidates k)

theorem populated (k : ℕ) : (candidates k).Nonempty :=
  ⟨_,k,le_rfl,rfl⟩

theorem corrected_floor (hk : 2 ≤ k) (hkn : k ≤ n) :
    1/(2*π^2) ≤ value k n + k/(n:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨R,_,he⟩ := minimizer hk hkn
  have e : 2*(k:ℝ)/n*n = 2*k := div_mul_cancel₀ _ hn.ne'
  have h := LatinFloor.proportion_bound (a:=2*(k:ℝ)/n)
    (by omega : 0 < k) (by omega : 2 ≤ n)
    (by rw [e]; linarith only [hk']) (by rw [e]; linarith only [hk']) R
  have h₁ : (6/π^2 - 2*(k:ℝ)/n)/12 ≤ scaled R.pos :=
    (le_div_iff₀ (pow_pos hn 3)).mpr h
  have h₂ : 1/(2*π^2) = (6/π^2)/12 := by ring
  rw [mul_div_assoc 2] at h₁
  rw [h₂,← he]
  linarith only [h₁,show 0 ≤ k/(n:ℝ) by positivity]

theorem floor_all (hk : 2 ≤ k) : ∀ x ∈ candidates k, 1/(2*π^2) ≤ x := by
  rintro _ ⟨n,hkn,rfl⟩
  exact corrected_floor hk hkn

theorem lower_constant (hk : 2 ≤ k) : 1/(2*π^2) ≤ constant k :=
  le_csInf (populated k) (floor_all hk)

theorem sandwich (hk : 2 ≤ k) (hkn : k ≤ n) :
    constant k - k/(n:ℝ) ≤ value k n ∧ value k n ≤ constant k + error k n := by
  constructor
  · apply sub_le_iff_le_add.mpr
    exact csInf_le (show BddBelow (candidates k) from ⟨_,fun _ hx => floor_all hk _ hx⟩)
      ⟨n,hkn,rfl⟩
  · apply sub_le_iff_le_add.mp
    apply le_csInf (populated k)
    rintro _ ⟨N,hkN,rfl⟩
    exact sub_le_iff_le_add.mpr (comparison hk hkn hkN)

theorem decay (k : ℕ) : Tendsto (fun n : ℕ => k/(n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem error_zero (k : ℕ) : Tendsto (error k) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => ((k:ℝ)/2)/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h₂ : Tendsto (fun n : ℕ => k*(2*(k:ℝ)+2)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold error
  simpa only [div_div,zero_add] using h₁.add h₂

theorem converges (hk : 2 ≤ k) : Tendsto (value k) atTop (𝓝 (constant k)) := by
  have h₁ := (tendsto_const_nhds (x:=constant k)).sub (decay k)
  have h₂ := (tendsto_const_nhds (x:=constant k)).add (error_zero k)
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    ((eventually_ge_atTop k).mono fun _ h => (sandwich hk h).1)
    ((eventually_ge_atTop k).mono fun _ h => (sandwich hk h).2)

/-- A single finite array of row permutations gives a limiting upper
bound. The parent may have coincident rows, even with N less than k. -/
theorem parent_witness (hk : 2 ≤ k) {N : ℕ} (hN : 0 < N) (P : Layout k N) :
    constant k ≤ scaled P + k/(N:ℝ) := by
  have h := (tendsto_const_nhds (x:=scaled P + k/(N:ℝ))).add (error_zero k)
  rw [add_zero] at h
  exact le_of_tendsto_of_tendsto (converges hk) h
    ((eventually_ge_atTop k).mono fun _ hkn => against_layout hk hkn hN P)

/-- The correction is the same for arbitrary permutation rows as for
Latin parents. Thus the larger class yields exactly the same infimum. -/
theorem arbitrary_infimum (hk : 2 ≤ k) :
    IsGLB {x : ℝ | ∃ N : ℕ, 0 < N ∧ ∃ P : Layout k N, scaled P + k/(N:ℝ) = x}
      (constant k) := by
  constructor
  · rintro _ ⟨N,hN,P,rfl⟩
    exact parent_witness hk hN P
  · intro b hb
    apply le_csInf (populated k)
    rintro _ ⟨n,hkn,rfl⟩
    obtain ⟨R,_,he⟩ := minimizer hk hkn
    exact hb ⟨n,by omega,R.pos,by rw [he]⟩

/-- The old estimate on unpainted rows now bounds the limit. -/
theorem upper_constant (hk : 2 ≤ k) : constant k ≤ 38 := by
  have h := (tendsto_const_nhds (x:=(38:ℝ))).add (decay k)
  rw [add_zero] at h
  apply le_of_tendsto_of_tendsto tendsto_const_nhds h
  refine (eventually_ge_atTop k).mono ?_
  intro n hkn
  have hn : 0 < n := by omega
  obtain ⟨P,hP⟩ := some_raw k n hk hkn
  have hm : scaled P ≤ 38 := by
    unfold scaled
    apply (div_le_iff₀ (show 0 < (n:ℝ)^3 by positivity)).mpr
    exact_mod_cast hP
  exact (parent_witness hk hn P).trans (add_le_add_left hm _)

end LatinLimit
end
