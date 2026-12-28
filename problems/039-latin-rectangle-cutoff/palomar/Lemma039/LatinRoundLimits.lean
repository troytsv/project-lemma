module

public import Lemma039.LatinRoundSequence

@[expose] public section

open Filter LatinSelect LatinRectangle
open scoped Topology
namespace LatinRound

/-- Either rounding has height within one of its real target. -/
theorem slope {a : ℝ} (ha : 0 ≤ a) {k n : ℕ → ℕ}
    (inc : StrictMono n) (pos : ∀ i, 0 < n i)
    (rounds : ∀ i, ⌊a*(n i:ℝ)⌋₊ = k i ∨ ⌈a*(n i:ℝ)⌉₊ = k i) :
    Tendsto (fun i => (k i:ℝ)/n i) atTop (𝓝 a) := by
  have hd : Tendsto (fun i => 1/(n i:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  have hlo : Tendsto (fun i => a - 1/(n i:ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub hd
  have hhi : Tendsto (fun i => a + 1/(n i:ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add hd
  have bounds (i : ℕ) :
      a*(n i:ℝ)-1 ≤ k i ∧ (k i:ℝ) ≤ a*n i+1 := by
    have hx : 0 ≤ a*(n i:ℝ) := by positivity
    rcases rounds i with h|h
    · rw [← h]
      constructor <;> linarith only [Nat.floor_le hx, Nat.lt_floor_add_one (a*(n i:ℝ))]
    · rw [← h]
      constructor <;> linarith only [Nat.le_ceil (a*(n i:ℝ)), Nat.ceil_lt_add_one hx]
  have hp (i : ℕ) : 0 < (n i:ℝ) := by exact_mod_cast pos i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro i
    rw [le_div_iff₀ (hp i), sub_mul, div_mul_cancel₀ _ (hp i).ne']
    exact (bounds i).1
  · intro i
    rw [div_le_iff₀ (hp i), add_mul, div_mul_cancel₀ _ (hp i).ne']
    exact (bounds i).2

/-- A single sequence of actual Latin boards for both exact height rules.
    The starts are strict, including at the threshold. The rate is asserted
    only above the threshold. -/
theorem subsequence (a : ℝ) (ha : cutoff ≤ a) (hi : a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ (k s t : ℕ → ℕ)
      (F : ∀ i, Rectangle (k i) (s i)) (C : ∀ i, Rectangle (k i) (t i)),
      StrictMono k ∧ StrictMono s ∧ StrictMono t ∧
      (∀ i, 2 ≤ k i ∧ k i < t i ∧ t i ≤ s i ∧ s i ≤ t i+1 ∧ s i < k (i+1) ∧
        s i = ⌈(k i:ℝ)/a⌉₊ ∧ t i = ⌊(k i:ℝ)/a⌋₊ ∧
        ⌊a*(s i:ℝ)⌋₊ = k i ∧ ⌈a*(t i:ℝ)⌉₊ = k i ∧
        score (F i) ≤ 1/((i:ℝ)+1) ∧ score (C i) ≤ 1/((i:ℝ)+1) ∧
        (cutoff < a → (s i:ℝ)*score (F i)^256 ≤ K ∧ (t i:ℝ)*score (C i)^256 ≤ K)) ∧
      Tendsto k atTop atTop ∧ Tendsto s atTop atTop ∧ Tendsto t atTop atTop ∧
      Tendsto (fun i => (k i:ℝ)/s i) atTop (𝓝 a) ∧
      Tendsto (fun i => (k i:ℝ)/t i) atTop (𝓝 a) ∧
      Tendsto (fun i => score (F i)) atTop (𝓝 0) ∧
      Tendsto (fun i => score (C i)) atTop (𝓝 0) := by
  obtain ⟨K,hK,R,hk,jump,mk,ms,mt⟩ := sequence a ha hi
  have hp : 0 ≤ a := le_trans (by norm_num) (cutoff_between.1.le.trans ha)
  have hpos (i : ℕ) : 0 < (R i).t := lt_of_le_of_lt (Nat.zero_le _) (R i).lo
  refine ⟨K,hK,fun i => (R i).k,fun i => (R i).s,fun i => (R i).t,
    fun i => (R i).F,fun i => (R i).C,mk,ms,mt,?_,
    mk.tendsto_atTop,ms.tendsto_atTop,mt.tendsto_atTop,?_,?_,?_,?_⟩
  · intro i
    exact ⟨hk i,(R i).lo,(R i).hi,(R i).gap,jump i,(R i).wf,(R i).wc,
      (R i).hf,(R i).hc,(R i).sf,(R i).sc,fun h => ⟨(R i).pf h,(R i).pc h⟩⟩
  · exact slope hp ms (fun i => (hpos i).trans_le (R i).hi) (fun i => Or.inl (R i).hf)
  · exact slope hp mt hpos (fun i => Or.inr (R i).hc)
  · exact tendsto_score (fun i => (R i).F) (fun i => (R i).sf)
  · exact tendsto_score (fun i => (R i).C) (fun i => (R i).sc)

end LatinRound
