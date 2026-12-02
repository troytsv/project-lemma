module

public import Mills018.Main
public import Mills018.Threshold.Many
public import Mills018.Threshold.Round

@[expose] public section
open Finset L14
namespace Mills018.Threshold

/-- The sparse test weighting uses only patterns in the originally specified family. -/
theorem sparse_counts {k v : ℕ} (s : Finset Edge) (n : Edge → ℕ)
    (hv : 2 ≤ v) (hi : Intersecting s) (mass : (∑ p ∈ s, n p) = v)
    (cap : ∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k)
    (ratio : 1171*k ≤ 357*v) : ∃ z : Near, z.s ⊆ s := by
  classical
  have vp : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  let c := (14052:ℝ)/v
  have cp : 0 < c := div_pos (by norm_num) vp
  let w := fun p => c * (n p : ℝ)
  have realMass : (∑ p ∈ s,(n p:ℝ)) = v := by exact_mod_cast mass
  have wm : (∑ p ∈ s, w p) = 14052 := by
    simp only [w,←mul_sum,realMass,c,div_mul_cancel₀ _ (ne_of_gt vp)]
  have rc : c * (k:ℝ) ≤ 4284 := by
    have h : (1171:ℝ)*k ≤ 357*v := by exact_mod_cast ratio
    dsimp [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ vp]
    linarith
  have capacity (i : Fin 14) : load s w i ≤ 4284 := by
    have hc : (∑ p ∈ s, if i ∈ p then (n p : ℝ) else 0) ≤ k := by exact_mod_cast cap i
    have eq : load s w i = c * (∑ p ∈ s, if i ∈ p then (n p : ℝ) else 0) := by
      simp only [load,w,mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
    rw [eq]
    exact (mul_le_mul_of_nonneg_left hc cp.le).trans rc
  obtain ⟨t,m,sub,small,pos,tot,loads⟩ := L14.sparse s w hi
    (fun p _ => mul_nonneg cp.le (Nat.cast_nonneg _)) wm (by norm_num)
  exact ⟨⟨t,m,small,hi.mono sub,pos,tot,fun i => (loads i).trans (capacity i)⟩,sub⟩

/-- Reduce an arbitrary covering above the explicit test ratio to a sparse
intersecting weighting at one fixed mass and one load cap. -/
theorem sparse_test {k v : ℕ} (hv : 2 ≤ v) (cover : Admits k v)
    (ratio : 1171*k ≤ 357*v) :
    ∃ (s : Finset Edge) (n : Edge → ℕ) (z : Near),
      Intersecting s ∧ (∑ p ∈ s,n p) = v ∧
      (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k) ∧ z.s ⊆ s := by
  obtain ⟨s,n,hi,mass,cap⟩ := counts_of_cover hv cover
  obtain ⟨z,sub⟩ := sparse_counts s n hv hi mass cap ratio
  exact ⟨s,n,z,hi,mass,cap,sub⟩

theorem price_ceiling {k v : ℕ} (cost : 21*v+9*((4*k-v)%3) ≤ 69*k) :
    v ≤ target k := by
  unfold target
  split_ifs with he
  · simp only [exceptional,mem_insert,mem_singleton] at he
    rcases he with h|h|h|h|h|h|h|h|h <;> omega
  · omega

end Mills018.Threshold
