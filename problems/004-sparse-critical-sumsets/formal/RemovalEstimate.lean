import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Tactic

namespace SparseTriangle

open SimpleGraph SimpleGraph.TripartiteFromTriangles

/-- A universal size bound obtained from triangle removal at density (1/169). -/
noncomputable def sizeBound : ℕ :=
  ⌈(triangleRemovalBound ((1 : ℝ) / 169))⁻¹⌉₊

/-- A tripartite graph on between n and 13n vertices cannot have n² edge-disjoint
triangles and no accidental triangles unless n satisfies the removal bound. -/
theorem bound_of_indices {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (t : Finset (α × β × γ)) [ExplicitDisjoint t] [NoAccidental t]
    {n : ℕ} (hn : 0 < n) (ht : t.card = n * n)
    (hlo : n ≤ Fintype.card α + Fintype.card β + Fintype.card γ)
    (hhi : Fintype.card α + Fintype.card β + Fintype.card γ ≤ 13 * n) :
    n ≤ sizeBound := by
  let ε : ℝ := 1 / 169
  let δ : ℝ := triangleRemovalBound ε
  let N := Fintype.card α + Fintype.card β + Fintype.card γ
  have hε : 0 < ε := by norm_num [ε]
  have hδ : 0 < δ := triangleRemovalBound_pos hε
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo' : (n : ℝ) ≤ N := by exact_mod_cast hlo
  have hhi' : (N : ℝ) ≤ 13 * (n : ℝ) := by exact_mod_cast hhi
  have hsq : (N : ℝ) ^ 2 ≤ (13 * (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg N) hhi' 2
  have hfar : (graph t).FarFromTriangleFree ε := by
    apply TripartiteFromTriangles.farFromTriangleFree
    change ε * ((N ^ 2 : ℕ) : ℝ) ≤ (t.card : ℝ)
    rw [ht, Nat.cast_mul, Nat.cast_pow]
    calc
      ε * (N : ℝ) ^ 2 ≤ ε * (13 * (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hε.le
      _ = (n : ℝ) * n := by dsimp [ε]; ring
  have hvertices : Fintype.card (α ⊕ β ⊕ γ) = N := by
    simp [N, add_assoc]
  have hlarge : δ * (N : ℝ) ^ 3 ≤ (n : ℝ) * n := by
    have h := hfar.le_card_cliqueFinset
    rw [hvertices, card_triangles t, ht, Nat.cast_mul] at h
    exact h
  have hcube : δ * (n : ℝ) ^ 3 ≤ (n : ℝ) * n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn'.le hlo' 3) hδ.le).trans hlarge
  have hmul : (n : ℝ) * δ ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos hn' 2)
    calc
      (n : ℝ) * δ * (n : ℝ) ^ 2 = δ * (n : ℝ) ^ 3 := by ring
      _ ≤ (n : ℝ) * n := hcube
      _ = 1 * (n : ℝ) ^ 2 := by ring
  have hinv : (n : ℝ) ≤ δ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hδ).2 hmul
  exact Nat.cast_le.mp (hinv.trans (Nat.le_ceil _))

end SparseTriangle

#print axioms SparseTriangle.bound_of_indices
