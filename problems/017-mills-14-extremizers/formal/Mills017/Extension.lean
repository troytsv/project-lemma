module

public import Mills017.BarkerChecks

@[expose] public section

open Finset
open scoped BigOperators

namespace Mills017

private theorem dual_sum (s : Finset L14.Edge) (w : L14.Edge → ℝ) :
    (∑ p ∈ s, (edgePrice p : ℝ) * w p) =
      ∑ i : Fin 14, (vertexPrice i : ℝ) * L14.load s w i := by
  calc
    _ = ∑ p ∈ s, ∑ i : Fin 14, (vertexPrice i : ℝ) * (if i ∈ p then w p else 0) := by
      apply sum_congr rfl
      intro p _
      simp only [edgePrice, Nat.cast_sum, sum_mul, mul_ite, mul_zero]
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      simp only [L14.load, mul_sum]

/-- A positive optimal support containing all Barker edges is the Barker system itself. -/
theorem canonicalOptimal (s : Finset L14.Edge) (w : L14.Edge → ℝ)
    (hi : L14.Intersecting s) (hsub : L14.witness ⊆ s)
    (hpos : ∀ p ∈ s, 0 < w p) (hmass : (∑ p ∈ s, w p) = 69)
    (hcap : ∀ i, L14.load s w i ≤ 21) :
    s = L14.witness ∧ ∀ p ∈ L14.witness, w p = (L14.witnessWeight p : ℝ) := by
  have he (p : L14.Edge) (hp : p ∈ s) :=
    compatiblePrice p (fun q hq => hi p hp q (hsub hq))
  have hpv (i : Fin 14) : 0 < (vertexPrice i : ℝ) := by exact_mod_cast price_pos i
  have hprice : (∑ i : Fin 14, (vertexPrice i : ℝ)) = 69 := by exact_mod_cast price_mass
  have hleft (p : L14.Edge) (hp : p ∈ s) :
      0 ≤ ((edgePrice p : ℝ) - 21) * w p := by
    apply mul_nonneg _ (hpos p hp).le
    exact sub_nonneg.mpr (by exact_mod_cast (he p hp).1)
  have hright (i : Fin 14) :
      0 ≤ (vertexPrice i : ℝ) * (21 - L14.load s w i) :=
    mul_nonneg (hpv i).le (sub_nonneg.mpr (hcap i))
  have hsum : (∑ p ∈ s, ((edgePrice p : ℝ) - 21) * w p) +
      (∑ i : Fin 14, (vertexPrice i : ℝ) * (21 - L14.load s w i)) = 0 := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, hmass, hprice,
      dual_sum]
    ring
  have hl0 : (∑ p ∈ s, ((edgePrice p : ℝ) - 21) * w p) = 0 := by
    linarith [Finset.sum_nonneg hleft,
      Finset.sum_nonneg (s := univ) (fun i _ => hright i)]
  have hr0 : (∑ i : Fin 14, (vertexPrice i : ℝ) * (21 - L14.load s w i)) = 0 := by
    linarith
  have hback : s ⊆ L14.witness := by
    intro p hp
    have hz := (sum_eq_zero_iff_of_nonneg hleft).mp hl0 p hp
    have heq : (edgePrice p : ℝ) = 21 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (hpos p hp).ne')
    exact (he p hp).2.mp (by exact_mod_cast heq)
  have hs : s = L14.witness := subset_antisymm hback hsub
  refine ⟨hs, weights_eq_of_load_eq w (fun i => ?_)⟩
  have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => hright j)).mp
    hr0 i (mem_univ i)
  have hload := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hpv i).ne')
  rw [← hs]
  exact hload.symm

end Mills017
