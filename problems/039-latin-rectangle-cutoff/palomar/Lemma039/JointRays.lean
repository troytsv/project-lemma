module

public import Lemma039.LatinRationalRay
public import Lemma039.LatinOrderedWire

@[expose] public section

/- Qualitative exact proportions. No quantitative restriction hypothesis. -/
open LatinRectangle LatinPhase
noncomputable section
namespace LatinCutoff

theorem ordered_subsets : LatinRay.SubsetInput := by
  apply LatinRay.from_all
  intro E _ _ _ m _ _ _
  exact LatinOrdered.bridge E m

theorem fixed_ray {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (ha : LatinSelect.cutoff < (u:ℝ)/v) (M : ℕ) :
    ∃ m C : ℕ, 2 ≤ m ∧ M ≤ m ∧ u^2 ∣ m ∧ B m < C ∧ C < m^2 ∧ B m * v = C * u ∧
      ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
        let k := B m * ((p-1)/2)
        let n := C * ((p-1)/2)
        5 ≤ p ∧ 2 ≤ k ∧ k < n ∧ (p-1)/2 ≤ k ∧ k*v = n*u ∧
        (k:ℝ)/n = (u:ℝ)/v ∧ ⌊(u:ℝ)/v*n⌋₊ = k ∧ ⌈(u:ℝ)/v*n⌉₊ = k ∧
        ∃ L : Rectangle k n, LatinSelect.score L < ε :=
  LatinRay.fixed_ray ordered_subsets hu huv ha M

theorem rounded {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (ha : LatinSelect.cutoff < (u:ℝ)/v) :
    ∃ C : ℕ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
      let n := C * ((p-1)/2)
      ∀ k : ℕ, k = ⌊(u:ℝ)/v*n⌋₊ ∨ k = ⌈(u:ℝ)/v*n⌉₊ →
        2 ≤ k ∧ k < n ∧ k*v = n*u ∧ ∃ L : Rectangle k n, LatinSelect.score L < ε :=
  LatinRay.rounded ordered_subsets hu huv ha

theorem rational_ray {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (ha : LatinSelect.cutoff < (u:ℝ)/v) (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ n k : ℕ, N ≤ k ∧ 2 ≤ k ∧ k < n ∧ k*v = n*u ∧
      (k:ℝ)/n = (u:ℝ)/v ∧ ∃ L : Rectangle k n, LatinSelect.score L < ε :=
  LatinRay.rational_ray ordered_subsets hu huv ha ε he N

end LatinCutoff
end
