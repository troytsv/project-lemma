module

public import Lemma039.UniformOrder
public import Lemma039.FullClasses
public import Lemma039.PointControl
public import Lemma039.RateExact
public import Lemma039.LatinOrderedWire

@[expose] public section

/- The finite order is constructed for every label type before the rate is used. -/
open Filter LatinRectangle LatinPhase
open scoped Topology
noncomputable section
namespace LatinCutoff

theorem ordered_copies : ∀ m : ℕ, ∀ [NeZero m], 2 ≤ m → ∀ S : Finset (H m),
    Stable Neg.neg S → LatinBridge.OrderedInput (Copies S) m :=
  by
    intro m _ _ S _
    exact LatinOrdered.bridge (Copies S) m

theorem copy_rate : LatinSelect.CopyRate :=
  (LatinBridge.ordered_join ordered_copies).1

theorem estimate14 : LatinSelect.Estimate14 :=
  (LatinBridge.ordered_join ordered_copies).2

theorem uniform_order_iff {a : ℝ} (ha : 0 < a) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ a * n →
        (∀ L : Rectangle k n, c * (n : ℝ)^3 ≤ (imbalance L : ℝ)) ∧
        ∃ X : Rectangle k n, (imbalance X : ℝ) ≤ C * (n : ℝ)^3 ∧
          ∀ L : Rectangle k n, imbalance X ≤ imbalance L) ↔
    a < 6 / Real.pi ^ 2 :=
  LatinSelect.uniform_order_iff estimate14 ha

theorem lower_threshold {a : ℝ} (ha : 0 < a) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ a * n → ∀ L : Rectangle k n, c * (n : ℝ)^3 ≤ (imbalance L : ℝ)) ↔
    a < 6 / Real.pi ^ 2 :=
  LatinSelect.lower_threshold estimate14 ha

theorem endpoint (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ n k : ℕ, N ≤ k ∧ 2 ≤ k ∧ k < n ∧
      LatinSelect.cutoff - ε < (k : ℝ) / n ∧ (k : ℝ) / n < LatinSelect.cutoff ∧
      ∃ L : Rectangle k n, LatinSelect.score L < ε :=
  LatinSelect.endpoint estimate14 ε he N

theorem diagonal :
    ∃ (n k : ℕ → ℕ) (L : ∀ i, Rectangle (k i) (n i)),
      Tendsto n atTop atTop ∧ Tendsto k atTop atTop ∧
      (∀ i, 2 ≤ k i ∧ k i < n i ∧ (k i : ℝ) / n i < LatinSelect.cutoff) ∧
      Tendsto (fun i => (k i : ℝ) / n i) atTop (𝓝 LatinSelect.cutoff) ∧
      Tendsto (fun i => LatinSelect.score (L i)) atTop (𝓝 0) :=
  LatinSelect.diagonal estimate14

theorem equation15 {a : ℝ} (ha : 1/2 ≤ a) (ha₀ : a ≤ LatinSelect.cutoff) :
    (LatinSelect.cutoff - a)/12 ≤ LatinSelect.rangeConstant a ∧
    LatinSelect.rangeConstant a ≤ 5/(3*a)*(LatinSelect.cutoff - a) :=
  LatinSelect.equation15 estimate14 ha ha₀

theorem upper15 {a : ℝ} (ha : 1/2 ≤ a) (ha₀ : a ≤ LatinSelect.cutoff) :
    LatinSelect.rangeConstant a ≤ 5/(3*a)*(LatinSelect.cutoff - a) :=
  LatinSelect.upper15 estimate14 ha ha₀

theorem zero_from_cutoff {a : ℝ} (ha : LatinSelect.cutoff ≤ a) :
    LatinSelect.rangeConstant a = 0 :=
  LatinSelect.zero_from_cutoff estimate14 ha

theorem exact_two_thirds (ε : ℝ) (he : 0 < ε) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
      let k := 24 * ((p-1)/2)
      let n := 36 * ((p-1)/2)
      5 ≤ p ∧ 2 ≤ k ∧ k < n ∧ (p-1)/2 ≤ k ∧ 3*k = 2*n ∧ (k:ℝ)/n = 2/3 ∧
      ∃ L : Rectangle k n, LatinSelect.score L < ε :=
  LatinSelect.exact_two_thirds estimate14 ε he

end LatinCutoff
end
