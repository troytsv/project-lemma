module

public import Lemma039.LatinDiscNumerics

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc

def epsilon (p : ℕ) : ℝ := 1 / (⌈Real.sqrt (width p)⌉₊ : ℝ)

theorem epsilon_size {p : ℕ} (hp : 5 ≤ p) :
    0 < epsilon p ∧ epsilon p ≤ 1/Real.sqrt (width p) := by
  have ht := zero_lt_one.trans_le (rate_terms hp).2.1
  have hc := Nat.le_ceil (Real.sqrt (width p))
  have hz := lt_of_lt_of_le ht hc
  exact ⟨div_pos one_pos hz, div_le_div_of_nonneg_left zero_le_one ht hc⟩

variable {p : ℕ} [Fact p.Prime] {K : ℝ} {F G : ℝ → ℝ}

theorem rank_rate (hp : 5 ≤ p) (hK : 1 ≤ K) (x y : ℝ)
    (hf : Controlled F K) (hg : Controlled G K) {e : ℝ} (he : 0 ≤ e)
    (hs : e ≤ 1/Real.sqrt (width p)) (X Y : ZMod p → ℝ)
    (hx : ∀ s, s ≠ 0 → |X s - (score x s - e*F (score x s))| ≤ K/width p)
    (hy : ∀ s, s ≠ 0 → |Y s - (score y s - e*G (score y s))| ≤ K/width p) :
    actualMean (change x y X Y) ≤ rate p K := by
  have hk := zero_lt_one.trans_le hK
  have hd := zero_lt_one.trans_le (rate_terms hp).1
  have hl : e*K ≤ K/Real.sqrt (width p) :=
    (mul_le_mul_of_nonneg_right hs hk.le).trans_eq (by ring)
  have ht := displacement_bound hp x y (controlled_scale hf he) (controlled_scale hg he)
    X Y (show 0 ≤ K/width p by positivity) hx hy
  exact ht.trans (price_rate hp hK (mul_nonneg he hk.le) hl)

theorem regular_eq (p : ℕ) [Fact p.Prime] :
    regular p = univ.filter (fun r : ZMod p => r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1) := by
  ext r
  simp only [regular_mem, mem_filter, mem_univ, true_and]

/-- The two midpoint hypotheses are needed only off the axes. -/
theorem folded_change (hp : 5 ≤ p) (hK : 1 ≤ K) (x y : ℝ)
    (hf : Controlled F K) (hg : Controlled G K) (X Y : ZMod p → ℝ)
    (hx : ∀ s, s ≠ 0 → |X s - (score x s - epsilon p*F (score x s))| ≤ K/width p)
    (hy : ∀ s, s ≠ 0 → |Y s - (score y s - epsilon p*G (score y s))| ≤ K/width p) :
    (∑ r : ZMod p with r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1,
      |lineMean r (fun s t => |X s - Y t| - |score x s - score y t|) -
       squareMean (fun s t => |X s - Y t| - |score x s - score y t|)|) / ((p:ℝ)-3) ≤
      7000*K^3*((Nat.log 2 p:ℝ)+2)^3/(width p * Real.sqrt (width p)) := by
  have h := rank_rate hp hK x y hf hg (epsilon_size hp).1.le (epsilon_size hp).2 X Y hx hy
  rw [actualMean, regular_eq, Nat.cast_sub (show 3 ≤ p by omega),
    Nat.cast_ofNat] at h
  exact h

end LatinDisc
