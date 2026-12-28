module

public import Lemma039.LatinRoundLimits
public import Lemma039.Estimate

@[expose] public section

/-! The original unnormalised minimum, evaluated after each height rounding. -/
open Filter LatinSelect LatinRectangle
open scoped Topology
noncomputable section
namespace LatinRound

def best (k n : ℕ) := optimum k n / (n:ℝ)^3

/-- The infimum is attained by a legal board at the dimensions used here. -/
theorem minimum {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ∃ L : Rectangle k n, score L = best k n ∧
      0 ≤ best k n ∧ ∀ X : Rectangle k n, best k n ≤ score X := by
  obtain ⟨L,eq,le⟩ := attains hn hk
  have hx : score L = best k n := by rw [score,best,eq]
  refine ⟨L,hx,by rw [← hx]; exact score_nonneg L,?_⟩
  intro X
  rw [← hx]
  exact div_le_div_of_nonneg_right (le X) (by positivity)

theorem via_board {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) (X : Rectangle k n) :
    0 ≤ best k n ∧ best k n ≤ score X := by
  obtain ⟨_,_,nonneg,h⟩ := minimum hn hk
  exact ⟨nonneg,h X⟩

/-- One common increasing sequence of prescribed heights, now for the
    minimum itself. The two increasing sequences of widths may differ. -/
theorem minimum_subsequence (a : ℝ) (ha : cutoff ≤ a) (hi : a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ k s t : ℕ → ℕ, StrictMono k ∧ StrictMono s ∧ StrictMono t ∧
      (∀ i, 2 ≤ k i ∧ k i < t i ∧ t i ≤ s i ∧ s i ≤ t i+1 ∧ s i < k (i+1) ∧
        ⌊a*(s i:ℝ)⌋₊ = k i ∧ ⌈a*(t i:ℝ)⌉₊ = k i ∧
        best (k i) (s i) ≤ 1/((i:ℝ)+1) ∧ best (k i) (t i) ≤ 1/((i:ℝ)+1) ∧
        (cutoff < a → (s i:ℝ)*best (k i) (s i)^256 ≤ K ∧
          (t i:ℝ)*best (k i) (t i)^256 ≤ K)) ∧
      Tendsto (fun i => best ⌊a*(s i:ℝ)⌋₊ (s i)) atTop (𝓝 0) ∧
      Tendsto (fun i => best ⌈a*(t i:ℝ)⌉₊ (t i)) atTop (𝓝 0) := by
  obtain ⟨K,hK,k,s,t,F,C,hk,hs,ht,data,_,_,_,_,_,lf,lc⟩ := subsequence a ha hi
  have bs (i : ℕ) : 0 ≤ best (k i) (s i) ∧ best (k i) (s i) ≤ score (F i) := by
    have h := (data i).2.1.trans_le (data i).2.2.1
    exact via_board (lt_of_le_of_lt (Nat.zero_le _) h) h.le _
  have bt (i : ℕ) : 0 ≤ best (k i) (t i) ∧ best (k i) (t i) ≤ score (C i) := by
    have h := (data i).2.1
    exact via_board (lt_of_le_of_lt (Nat.zero_le _) h) h.le _
  refine ⟨K,hK,k,s,t,hk,hs,ht,?_,?_,?_⟩
  · intro i
    obtain ⟨lo,h,ord,gap,jump,_,_,hf,hc,sf,sc,rate⟩ := data i
    refine ⟨lo,h,ord,gap,jump,hf,hc,(bs i).2.trans sf,(bt i).2.trans sc,?_⟩
    intro large
    exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bs i).1 (bs i).2 256)
      (Nat.cast_nonneg _)).trans (rate large).1,
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bt i).1 (bt i).2 256)
      (Nat.cast_nonneg _)).trans (rate large).2⟩
  · have he : ∀ i, ⌊a*(s i:ℝ)⌋₊ = k i := fun i => (data i).2.2.2.2.2.2.2.1
    simp only [he]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lf
      (fun i => (bs i).1) (fun i => (bs i).2)
  · have he : ∀ i, ⌈a*(t i:ℝ)⌉₊ = k i := fun i => (data i).2.2.2.2.2.2.2.2.1
    simp only [he]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lc
      (fun i => (bt i).1) (fun i => (bt i).2)

end LatinRound
end
