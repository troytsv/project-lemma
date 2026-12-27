module

public import Lemma036.MedianCuts
public import Lemma036.LimitEntries

@[expose] public section

/-! Project Lemma 010's median argument for the fixed-height constant.
Use the real cut formula and signed estimate already needed by the cosine
bound. The corrected Latin infimum gives the result for arbitrary parents. -/

open Finset LatinRectangle LatinFloor
open scoped Topology
noncomputable section
namespace LatinMedian

/-- Pull the median signs back from the first row to the symbols. -/
theorem mirror {n : ℕ} (p : Equiv.Perm (Fin n)) :
    energy (fun i => w n (p i)) p = cutEnergy n := by
  rw [energy_eq_cut_sum _ _ ((Equiv.sum_comp p (w n)).trans (sum_w n))]
  unfold cutEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun t : ℝ => t ^ 2)
    (Equiv.sum_comp p (fun i => if i.val < j then w n i else 0))

/-- Problem 010, finite_lower_bound, in the real normalization of signed_real. -/
theorem finite_lower_bound {k n : ℕ} (hk : 0 < k) (R : Rectangle k n) :
    (n : ℝ)^3 - n - 2 * k * n * ((n : ℝ) + 1) ≤ 12 * (imbalance R : ℝ) := by
  let a : Fin k := ⟨0,hk⟩
  let x := fun i => w n (R.pos a i)
  have hz : ∑ i, x i = 0 := (Equiv.sum_comp (R.pos a) (w n)).trans (sum_w n)
  have hb (i) : |x i| ≤ 1 := abs_w_le_one n _
  have nonneg (r : Fin k) : 0 ≤ energy x (R.pos r) := by
    rw [energy_eq_cut_sum _ _ hz]
    positivity
  have norm : (∑ i, (x i)^2) ≤ (n:ℝ) := by
    have h (i) : (x i)^2 ≤ 1 := by
      rw [sq]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      simpa using mul_le_mul (hb i) (hb i) (abs_nonneg _) zero_le_one
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have line : cutEnergy n ≤ ∑ i, energy x (R.pos i) := by
    rw [← mirror (R.pos a)]
    exact Finset.single_le_sum (f := fun i => energy x (R.pos i)) (fun i _ => nonneg i)
      (Finset.mem_univ a)
  have diagonal := mul_le_mul_of_nonneg_left norm
    (show 0 ≤ (k:ℝ)*((n:ℝ)+1)/3 by positivity)
  linarith only [cutEnergy_lower n,line,signed_real R x hz hb,diagonal]

end LatinMedian

namespace LatinLimit
open LatinGrid Filter

/-- Keep the parent-width correction before taking the infimum. -/
theorem twelfth_minimum {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (1:ℝ) / 12 ≤ value k n + (k:ℝ)/n := by
  obtain ⟨R,_,e⟩ := minimizer hk hkn
  rw [← e]
  change (1:ℝ)/12 ≤ (imbalance R:ℝ)/(n:ℝ)^3 + (k:ℝ)/n
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < (n:ℝ) := by linarith only [hn]
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have a := mul_le_mul_of_nonneg_right hk' hp.le
  have b := mul_le_mul_of_nonneg_left hn (show 0 ≤ (k:ℝ)*n by positivity)
  have lower := LatinMedian.finite_lower_bound (by omega : 0 < k) R
  field_simp
  nlinarith only [a,b,lower,hp]

theorem twelfth {k : ℕ} (hk : 2 ≤ k) : (1:ℝ)/12 ≤ constant k := by
  apply le_csInf (populated k)
  rintro _ ⟨n,hkn,rfl⟩
  exact twelfth_minimum hk hkn

theorem twelfth_layout {k N : ℕ} (hk : 2 ≤ k) (hN : 0 < N) (P : Layout k N) :
    (1:ℝ)/12 ≤ scaled P + k/(N:ℝ) :=
  (twelfth hk).trans (parent_witness hk hN P)

/-- The fixed-height theorem with the lower constant of Project Lemma 010.
The two-sided errors and the infimum are for the very same number. -/
theorem fixed_twelfth (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 1/12 ≤ c ∧ c ≤ 38 ∧
    IsGLB {x : ℝ | ∃ N : ℕ, 0 < N ∧ ∃ P : LatinGrid.Layout k N, scaled P + k/(N:ℝ) = x} c ∧
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 c) ∧ ∀ n : ℕ, k ≤ n →
      (∃ B : Fin k → Equiv.Perm (Fin n),
        (∀ j, Function.Injective (fun i => B i j)) ∧
        (∀ L : Fin k → Equiv.Perm (Fin n),
          (∀ j, Function.Injective (fun i => L i j)) → entry_score B ≤ entry_score L) ∧
        (entry_score B:ℝ)/(n:ℝ)^3 = f n) ∧
      c - k/(n:ℝ) ≤ f n ∧
      f n ≤ c + k/(2*√(n:ℝ)) + k*(2*(k:ℝ)+2)/n ∧
      ∀ N : ℕ, k ≤ N →
        f n ≤ f N + k/(N:ℝ) + k/(2*√(n:ℝ)) + k*(2*(k:ℝ)+2)/n := by
  obtain ⟨c,_,hi,glb,rest⟩ := fixed_height k hk
  have e : c = constant k := glb.unique (arbitrary_infimum hk)
  exact ⟨c,e.symm ▸ twelfth hk,hi,glb,rest⟩

end LatinLimit
end
