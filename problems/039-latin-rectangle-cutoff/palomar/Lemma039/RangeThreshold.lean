module

public import Lemma039.Selection
public import Lemma039.LowerSelection
public import Lemma039.RangeInf

@[expose] public section

open Filter LatinRectangle
noncomputable section
namespace LatinSelect

/-- At large widths the infimum defining c(a) really uses minima.
The set on the last line is the set of normalized optima at that n. -/
theorem physical_minima {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, IsLeast
      {x : ℝ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ (k:ℝ) ≤ a*n ∧ optimum k n / (n:ℝ)^3 = x}
      (rangeVal a n) := by
  refine ((eventually_gt_atTop 0).and (eventually_feasible ha)).mono ?_
  rintro n ⟨hn,j,hj,hja,⟨X⟩⟩
  have bound : ∀ {k : ℕ}, Rectangle k n → k ≤ n := by
    intro k L
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective _ (L.distinctColumns ⟨0,hn⟩)
  let S := {k : ℕ | 2 ≤ k ∧ k ≤ n ∧ (k:ℝ) ≤ a*n}
  have hS : S.Finite := (Set.finite_Iic n).subset (fun _ hk => hk.2.1)
  obtain ⟨k,⟨hk,hkn,hka⟩,hm⟩ :=
    Set.exists_min_image S (fun k => optimum k n / (n:ℝ)^3) hS ⟨j,hj,bound X,hja⟩
  obtain ⟨L,hL,_⟩ := attains hn hkn
  have he : rangeVal a n = optimum k n / (n:ℝ)^3 := by
    apply le_antisymm
    · rw [←hL]; exact rangeVal_le_score hk hka L
    · unfold rangeVal
      refine le_csInf ⟨score X,j,hj,hja,X,rfl⟩ ?_
      rintro _ ⟨r,hr,hra,R,rfl⟩
      obtain ⟨Y,hY,hmin⟩ := attains hn (bound R)
      refine (hm r ⟨hr,bound R,hra⟩).trans ?_
      rw [←hY]
      exact div_le_div_of_nonneg_right (hmin R) (by positivity)
  rw [he]
  refine ⟨⟨k,hk,hkn,hka,rfl⟩,?_⟩
  rintro _ ⟨r,hr,hrn,hra,rfl⟩
  exact hm r ⟨hr,hrn,hra⟩

private theorem upper_examples (h : Estimate14) {a : ℝ} (ha : 1/2 ≤ a) (ha₀ : a ≤ cutoff) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n k : ℕ, N ≤ n ∧ 2 ≤ k ∧
      (k : ℝ) ≤ a * n ∧ ∃ L : Rectangle k n, score L ≤ 5/(3*a)*(cutoff-a) + ε := by
  intro ε he N
  obtain ⟨n,k,hN,hk,hn,_,hka,L,hL⟩ := cofinal h ha ha₀ he N
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨n,k,hN.trans hn.le,hk,((div_lt_iff₀ hn').mp hka).le,L,hL.le⟩

theorem upper15 (h : Estimate14) {a : ℝ} (ha : 1/2 ≤ a) (ha₀ : a ≤ cutoff) :
    rangeConstant a ≤ 5/(3*a)*(cutoff-a) :=
  rangeConstant_le (upper_examples h ha ha₀)

theorem both15 (h : Estimate14) (hs : Spectral) {a : ℝ} (ha : 1/2 ≤ a) (ha₀ : a ≤ cutoff) :
    (cutoff-a)/12 ≤ rangeConstant a ∧ rangeConstant a ≤ 5/(3*a)*(cutoff-a) := by
  have hap : 0 < a := by linarith
  exact ⟨le_rangeConstant (upper_examples h ha ha₀)
    (eventually_feasible hap) (eventually_score_lower hs hap), upper15 h ha ha₀⟩

theorem zero_from_cutoff (h : Estimate14) {a : ℝ} (ha : cutoff ≤ a) :
    rangeConstant a = 0 := by
  refine le_antisymm (rangeConstant_le ?_) (rangeConstant_nonneg a)
  intro ε he N
  obtain ⟨n,k,hN,hk,hn,_,hka,L,hL⟩ := endpoint h ε he N
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨n,k,hN.trans hn.le,hk,((div_lt_iff₀ hn').mp (hka.trans_le ha)).le,L,
    (zero_add ε).symm ▸ hL.le⟩

/-- Positive uniform *lower* cubic order, on all sufficiently large
widths. No all-width upper theorem is assumed here. -/
theorem uniform_iff (h : Estimate14) (hs : Spectral) {a : ℝ} (ha : 0 < a) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k:ℝ) ≤ a*n → ∀ L : Rectangle k n, c * (n:ℝ)^3 ≤ (imbalance L:ℝ)) ↔
    a < cutoff := by
  constructor
  · rintro ⟨c,hc,hw⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 hw
    by_contra! hh
    obtain ⟨n,k,hn,hk,_,hkn,L,hL⟩ := no_uniform h hh c hc N
    exact hL.not_ge (hN n hn k hk hkn.le L)
  · exact uniform_below hs ha

end LatinSelect
end
