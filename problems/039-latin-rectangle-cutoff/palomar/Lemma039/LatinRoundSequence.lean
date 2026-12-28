module

public import Lemma039.LatinRoundResult
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Filter LatinSelect LatinRectangle
open scoped Topology
namespace LatinRound

/-- The two boards belonging to a single prescribed height. -/
structure Pair (a K ε : ℝ) where
  k : ℕ
  s : ℕ
  t : ℕ
  lo : k < t
  hi : t ≤ s
  gap : s ≤ t + 1
  wf : s = ⌈(k:ℝ) / a⌉₊
  wc : t = ⌊(k:ℝ) / a⌋₊
  hf : ⌊a * (s:ℝ)⌋₊ = k
  hc : ⌈a * (t:ℝ)⌉₊ = k
  F : Rectangle k s
  C : Rectangle k t
  sf : score F ≤ ε
  sc : score C ≤ ε
  pf : cutoff < a → (s:ℝ) * score F ^ 256 ≤ K
  pc : cutoff < a → (t:ℝ) * score C ^ 256 ≤ K

/-- Small heights may give a square for the ceiling prescription.
    Raise the height threshold before taking the two boards. -/
private theorem large_pair (a : ℝ) (ha : cutoff ≤ a) (hi : a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ x : Pair a K ε, A < x.k := by
  obtain ⟨K,hK,choose⟩ := paired a ha hi
  have hp : 0 < a := lt_of_lt_of_le (lt_trans (by norm_num) cutoff_between.1) ha
  obtain ⟨b,hb⟩ := exists_nat_gt (a / (1-a))
  refine ⟨K,hK,?_⟩
  intro ε he A
  obtain ⟨k,hk,s,t,_,ord,gap,wf,wc,hf,hc,F,C,⟨sf,pf⟩,sc,pc⟩ := choose ε he (max b A)
  have step : a / (1-a) < (k:ℝ) := hb.trans (by
    exact_mod_cast (lt_of_le_of_lt (le_max_left b A) hk))
  have lt : k < t := by
    rw [wc]
    apply Nat.le_floor
    rw [le_div_iff₀ hp]
    push_cast
    linarith only [(div_lt_iff₀ (sub_pos.mpr hi)).mp step]
  exact ⟨⟨k,s,t,lt,ord,gap,wf,wc,hf,hc,F,C,sf,sc,pf,pc⟩,
    lt_of_le_of_lt (le_max_right b A) hk⟩

noncomputable def tolerance (i : ℕ) : ℝ := 1 / ((i:ℝ) + 1)

/-- Bound the next height by the previous larger width. This separates
    the steps even when the two boards within a step have equal widths. -/
theorem sequence (a : ℝ) (ha : cutoff ≤ a) (hi : a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ seq : ∀ i : ℕ, Pair a K (tolerance i),
      (∀ i, 2 ≤ (seq i).k) ∧
      (∀ i, (seq i).s < (seq (i+1)).k) ∧
      StrictMono (fun i => (seq i).k) ∧
      StrictMono (fun i => (seq i).s) ∧
      StrictMono (fun i => (seq i).t) := by
  obtain ⟨K,hK,hit⟩ := large_pair a ha hi
  have ε (i : ℕ) : 0 < tolerance i := by unfold tolerance; positivity
  let pick (i A : ℕ) := Classical.choose (hit (tolerance i) (ε i) A)
  let bound : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) 1 (fun i A => (pick i A).s)
  let seq (i : ℕ) := pick i (bound i)
  have step (i : ℕ) : bound i < (seq i).k :=
    Classical.choose_spec (hit (tolerance i) (ε i) (bound i))
  have jump (i : ℕ) : (seq i).s < (seq (i+1)).k := step (i+1)
  have rise (i : ℕ) : (seq i).k < (seq i).s := (seq i).lo.trans_le (seq i).hi
  have inc : StrictMono (fun i => (seq i).k) :=
    strictMono_nat_of_lt_succ fun i => (rise i).trans (jump i)
  exact ⟨K,hK,seq,fun i => le_trans (show 2 ≤ (seq 0).k from step 0)
    (inc.monotone (Nat.zero_le i)),jump,inc,
    strictMono_nat_of_lt_succ fun i => (jump i).trans (rise (i+1)),
    strictMono_nat_of_lt_succ fun i =>
      (seq i).hi.trans_lt ((jump i).trans (seq (i+1)).lo)⟩

theorem tendsto_score {s k : ℕ → ℕ} (F : ∀ i, Rectangle (k i) (s i))
    (small : ∀ i, score (F i) ≤ tolerance i) :
    Tendsto (fun i => score (F i)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun i => score_nonneg (F i)) small

end LatinRound
