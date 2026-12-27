module

public import Lemma036.LimitConstant

@[expose] public section

open LatinRectangle LatinFloor Real Filter
open scoped Topology
noncomputable section
namespace LatinLimit
variable {k n : ℕ}

/-- Read a minimizing rectangle left to right and certify its price
against every admissible arrangement of the entries. -/
theorem best_entries (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ B : Fin k → Equiv.Perm (Fin n),
      (∀ j, Function.Injective (fun i => B i j)) ∧
      (∀ L : Fin k → Equiv.Perm (Fin n),
        (∀ j, Function.Injective (fun i => L i j)) → entry_score B ≤ entry_score L) ∧
      (entry_score B:ℝ)/(n:ℝ)^3 = value k n := by
  obtain ⟨R,hR,he⟩ := minimizer hk hkn
  exact ⟨fun i => (R.pos i).symm,(column_iff _).mpr R.distinctColumns,
    fun L hL => hR ⟨_, (column_iff L).mp hL⟩, he⟩

/-- The value function refers only to admissible widths. For every such
width the displayed rows attain the rational minimum. The same c works
both for the two error estimates and for the limit. -/
theorem fixed_height (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 1/(2*π^2) ≤ c ∧ c ≤ 38 ∧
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
  refine ⟨constant k, lower_constant hk, upper_constant hk, arbitrary_infimum hk,
    value k, converges hk, ?_⟩
  intro n hkn
  refine ⟨best_entries hk hkn, (sandwich hk hkn).1, ?_, ?_⟩
  · rw [add_assoc]
    exact (sandwich hk hkn).2
  · intro N hkN
    rw [add_assoc (value k N + _)]
    exact comparison hk hkn hkN

end LatinLimit
end
