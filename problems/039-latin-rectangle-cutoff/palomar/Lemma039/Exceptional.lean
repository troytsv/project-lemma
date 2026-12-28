module

public import Lemma039.Mixture
public import Lemma039.Copies

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {I E : Type*} [Fintype I] [Fintype E] {m p : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {x : ZMod p}
  {μ : Law I} {z : E → H m} {g : I → E → ℝ → ℝ} {τ : E → E}

theorem Law.abs_mean (μ : Law I) (f : I → ℝ) {y e : ℝ} (hf : ∀ i, |f i - y| ≤ e) :
    |(∑ i, μ.w i * f i) - y| ≤ e := by
  have he : (∑ i, μ.w i * f i) - y = ∑ i, μ.w i * (f i-y) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,μ.sum_one,one_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, μ.w i * e := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (μ.nonneg i)]
      exact mul_le_mul_of_nonneg_left (hf i) (μ.nonneg i)
    _ = e := by rw [← sum_mul,μ.sum_one,one_mul]

theorem lineMean_abs {r : ZMod p} (f h : ZMod p → ZMod p → ℝ) {e : ℝ}
    (he : ∀ s ∈ LatinPhase.star p, |f s (r*s) - h s (r*s)| ≤ e) :
    |lineMean r f - lineMean r h| ≤ e := by
  have hw := width_pos (Fact.out : p.Prime).one_lt
  rw [lineMean,lineMean,← sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw, lineSum,
    lineSum,← sum_sub_distrib,mul_comm e,← star_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)

/-- For the finite exception only the closeness of the *individual* midranks
    is used. No hypothesis about a joint distribution of the two positions. -/
def CloseRanks (p : ℕ) [Fact p.Prime] (z : E → H m) (g : I → E → ℝ → ℝ) (e : ℝ) :=
  ∀ i b, b ∈ L m → ∀ a s, s ∈ LatinPhase.star p →
    |mid z (g i) b a s - score (theta b (z a)) s| ≤ e

theorem observation_close (μ : Law I) (hT : Transversal T) (hx : x ∈ T)
    (hg : ∀ i, Compatible τ z (g i)) {e : ℝ} (h : CloseRanks p z g e) (a c : E) :
    |observation μ z g T (a,x) (c,x) - rawLine (1 : ZMod p) (z a) (z c)| ≤ 2*e := by
  rw [observation_line μ hT hx hg, div_self (hT.ne_zero hx),rawLine,← rowMean_sub]
  apply rowMean_abs
  intro b hb
  apply lineMean_abs
  intro s hs
  rw [one_mul]
  apply μ.abs_mean (fun i => midDist z (g i) a c b s s)
  intro i
  rw [midDist,raw]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (h i b hb a s hs) (h i b hb c s hs)).trans
    (two_mul e).ge)

theorem target_error (n : ℕ) (hn : 0 < n) : |1/3 - target n| = 1/(3*(n:ℝ)) := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_sub_comm,target,show ((n:ℝ)+1)/(3*n)-1/3 = 1/(3*(n:ℝ)) by field_simp; ring]
  exact abs_of_nonneg (by positivity)

variable [DecidableEq E]

omit [Fintype E] in
theorem same_base_bound (hp : 5 ≤ p) (z : E → H m) {a c : E} (hne : a ≠ c) :
    |rawLine (1 : ZMod p) (z a) (z c) - 1/3| ≤ 2/width p + collision z a c/3 := by
  have hw := width_pos (Fact.out : p.Prime).one_lt
  rw [collision_bit]
  by_cases he : z a = z c
  · rw [ite_eq_left ⟨hne,he⟩,he]
    have h0 : rawLine (1 : ZMod p) (z c) (z c) = 0 := by
      simp [rawLine,rowMean,lineMean,lineSum,raw]
    rw [h0,zero_sub,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/3)]
    exact le_add_of_nonneg_left (by positivity)
  · have h := class_diagonal_error hp he
    rw [abs_mul, abs_of_pos hw,mul_comm] at h
    simp only [he,and_false,ite_false,zero_div,add_zero]
    exact (le_div_iff₀ hw).mpr h

theorem exceptional_bound (μ : Law I) (hp : 5 ≤ p) (hT : Transversal T) (hx : x ∈ T)
    (hg : ∀ i, Compatible τ z (g i)) {e : ℝ} (h : CloseRanks p z g e) {a c : E} (hne : a ≠ c) :
    |observation μ z g T (a,x) (c,x) - target (symbols E T).card| ≤
      2*e + 2/width p + 1/(3*((symbols E T).card : ℝ)) + collision z a c/3 := by
  have hn : 0 < (symbols E T).card := card_pos.mpr ⟨(a,x),mem_product.mpr ⟨mem_univ _,hx⟩⟩
  refine (abs_sub_le _ (rawLine (1:ZMod p) (z a) (z c)) _).trans ?_
  have h1 := observation_close μ hT hx hg h a c
  have h2 := (abs_sub_le (rawLine (1:ZMod p) (z a) (z c)) (1/3)
    (target (symbols E T).card)).trans (add_le_add (same_base_bound hp z hne) (target_error _ hn).le)
  linarith only [h1,h2]

end LatinPhase
end
