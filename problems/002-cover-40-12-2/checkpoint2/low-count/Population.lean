import Mathlib.Tactic

/-! Arithmetic consequences of the odd-support and triple-intersection arguments.
The reduction of a covering to these hypotheses is given in PARITY.md and POPULATION.md. -/
namespace CoverForty

theorem odd_load_budget (k : ℕ) (points : Finset (Fin 40)) (load : Fin 40 → ℕ)
    (odd : k % 2 = 1) (even : ∀ i, load i % 2 = 0)
    (hits : ∀ i, k ≤ load i) (marked : ∀ i ∈ points, k+3 ≤ load i)
    (capacity : ∑ i, load i ≤ 48*k) : 40 + 2*points.card ≤ 8*k := by
  classical
  have localBound (i : Fin 40) :
      k+1+(if i ∈ points then 2 else 0) ≤ load i := by
    split_ifs with hi
    · exact marked i hi
    · have h := even i
      have h' := hits i
      omega
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 40))) (fun i _ => localBound i)
  simp [Finset.sum_add_distrib, Finset.sum_ite_mem] at h
  omega

theorem population_cap (n d x y : ℤ) (prior : n ≤ 29) (doubles : d ≤ 6)
    (singles : x+2*y ≤ n-2*d)
    (gram : 961*n^2-20370*n ≤ 6300*(2*x+y)+18900*d)
    (light : 3 ≤ x → (4*n-10)^2 ≤ 10*(n^2+8*n)) : n ≤ 27 := by
  by_contra! h
  have cases : n = 28 ∨ n = 29 := by omega
  rcases cases with rfl | rfl <;> norm_num at gram light <;> omega

#print axioms odd_load_budget
#print axioms population_cap
end CoverForty
