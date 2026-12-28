module

public import Lemma039.CutoffResult
public import Lemma039.Cubic

@[expose] public section

open LatinRectangle
noncomputable section
namespace LatinSelect

/-- On the interval of heights, genuine two-sided cubic order is now
    equivalent to the strict inequality, conditional only on (14).
    The positive side invokes the sealed all-width proof on the same
    rational imbalance. The negative side uses cofinal widths. -/
theorem uniform_order_iff (h : Estimate14) {a : ℝ} (ha : 0 < a) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, 2 ≤ k → (k:ℝ) ≤ a*n →
        (∀ L : Rectangle k n, c*(n:ℝ)^3 ≤ (imbalance L:ℝ)) ∧
        ∃ X : Rectangle k n, (imbalance X:ℝ) ≤ C*(n:ℝ)^3 ∧
          ∀ L : Rectangle k n, imbalance X ≤ imbalance L) ↔
    a < cutoff := by
  constructor
  · rintro ⟨c,_,hc,_,N,hN⟩
    by_contra! hbad
    obtain ⟨n,k,hn,hk,_,hk',L,hL⟩ := no_uniform h hbad c hc N
    exact hL.not_ge ((hN n hn k hk hk'.le).1 L)
  · exact LatinFloor.uniform_cubic a ha

end LatinSelect
end
