module

public import Lemma039.LatinQuickEnergy
public import Lemma039.LatinQuickCuts

@[expose] public section

/-! One expectation controls all three costs. The prefix penalty is
paid in the same expectation, before selecting any realization. -/
open Finset LatinGrid
noncomputable section
namespace LatinQuick
variable {ι : Type} [Fintype ι] {N k s d j : ℕ} [NeZero N]

theorem size_var (hs : s ≤ N) :
    avg (fun g : Keys N => ((sample s g).card - (s:ℚ))^2) ≤ (s:ℚ) := by
  have a := sample_sq hs (fun _ => (1:ℚ))
  simpa only [shift,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,
    div_mul_cancel₀ (s:ℚ) (by exact_mod_cast NeZero.ne N : (N:ℚ) ≠ 0)] using a

theorem err_mean (A : ι → Fin N → ℚ) (hs : s ≤ N) :
    avg (fun g : Keys N => err A s (sample s g)) ≤ (s:ℚ)/N * mass A := by
  have hx : mass A = ∑ i, ∑ z, (A i z)^2 := sum_comm
  unfold err
  rw [ave_sum,hx,mul_sum]
  exact sum_le_sum fun i _ => sample_sq hs (A i)

def pot (A : ι → Fin N → ℚ) (s : ℕ) (T : Finset (Fin N)) (Q : ℚ) : ℚ :=
  (N:ℚ)*(err A s T + ∑ z ∈ T, weight A z) + Q*((T.card:ℚ) - s)^2

theorem pot_mean (A : ι → Fin N → ℚ) (hs : s ≤ N) {Q : ℚ} (hm : mass A ≤ Q) :
    avg (fun g : Keys N => pot A s (sample s g) Q) ≤ 3*s*Q := by
  unfold pot
  rw [ave_add,ave_mul,ave_add,ave_mul,sample_mean hs]
  have a := mul_le_mul_of_nonneg_left (err_mean A hs) (Nat.cast_nonneg (α:=ℚ) N)
  have b : (N:ℚ)*(s/(N:ℚ)*mass A) = (s:ℚ)*mass A := by
    have hN : (N:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
  have c := mul_le_mul_of_nonneg_left (size_var hs) ((mass_nn A).trans hm)
  have u := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) s)
  unfold mass at *
  linarith only [a,b,c,u]

/-- One and the same realization avoids the bad cuts and pays for the
selected labels, the vector sum and the mismatch in cardinality. -/
theorem one_sample (P : Layout k N) (A : ι → Fin N → ℚ)
    {Q : ℚ} (hq : 0 < Q) (hm : mass A ≤ Q)
    (h : 0 < s) (hs : s ≤ N) (hd : s ≤ d^2) (hj : 16*k*(N+1) ≤ 2^j) :
    ∃ g : Keys N, ¬Bad P s d j g ∧ pot A s (sample s g) Q < 4*s*Q := by
  have dpos : 0 < d := by
    by_contra h0
    rw [show d = 0 by omega] at hd
    simp at hd
    omega
  let price : ℚ := 5*s*Q
  let charge (g : Keys N) := pot A s (sample s g) Q + price*tag (Bad P s d j g)
  have hq' : 0 < (s:ℚ)*Q := by positivity
  have pos : 0 ≤ price := by unfold price; positivity
  have value : avg charge < 4*s*Q := by
    have b := mul_le_mul_of_nonneg_left (odds_bad P hs dpos hd hj) pos
    unfold charge
    rw [ave_add,ave_mul]
    unfold odds at b
    unfold price at b ⊢
    linarith only [pot_mean A hs hm,b,hq']
  obtain ⟨g,hg⟩ := ave_has charge
  have chosen := hg.trans_lt value
  unfold charge at chosen
  have hp : 0 ≤ pot A s (sample s g) Q :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg N)
      (add_nonneg (err_nn _ _ _) (sum_nonneg fun _ _ => weight_nn _ _)))
      (mul_nonneg hq.le (sq_nonneg _))
  have good : ¬ Bad P s d j g := by
    intro bad
    rw [tag_on bad] at chosen
    unfold price at chosen
    linarith only [hp,chosen,hq']
  rw [tag_off good,mul_zero,add_zero] at chosen
  exact ⟨g,good,chosen⟩

end LatinQuick
end
