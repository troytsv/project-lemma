module

public import Lemma039.LatinLawBounds
public import Lemma039.LatinLawProfiles

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinLaw

def cost (E : Type*) [Fintype E] : ℝ :=
  totalPrice (lipK E) (marginN E) + 4 * LatinCalibration.scale (lipK E) (marginN E)

/-- This factor only depends on the number of classes and fixed modulus. -/
def factor (E : Type*) [Fintype E] (m : ℕ) : ℝ :=
  (B m:ℝ)/4 * (cost E + 29) + (B m:ℝ)/3

theorem cost_nonneg (E : Type*) [Fintype E] : 0 ≤ cost E := by
  unfold cost totalPrice crossPrice LatinCalibration.allowance LatinCalibration.scale lipK marginN root
  positivity

theorem factor_nonneg (E : Type*) [Fintype E] (m : ℕ) : 0 ≤ factor E m := by
  have h := cost_nonneg E
  unfold factor
  positivity

variable (E : Type*) [Fintype E] {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}

theorem eps_rate (hp : 5 ≤ p) :
    eps p ≤ width p * LatinDisc.rate p (bound E) := by
  have d := wide p
  have l : 1 ≤ LatinDisc.levels p := le_trans (by norm_num) (LatinDisc.levels_ge p)
  have h : (1:ℝ) ≤ 7000 * bound E ^ 3 * (LatinDisc.levels p)^3 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (bound_ge E))) (one_le_pow₀ l)
  rw [eps_eq]
  refine (LatinDisc.epsilon_size hp).2.trans ?_
  refine (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)).trans ?_
  unfold LatinDisc.rate
  have s := Real.sqrt_pos_of_pos d
  apply le_of_eq
  field_simp

/-- The row and symbol populations use the half-width transversal.
    The empirical correction and slope rate use the full nonzero width. -/
theorem allowance_eq (n : ℕ) :
    width p * LatinPhase.allowance p n (near E p) (bill E p) (LatinDisc.rate p (bound E)) =
      cost E * eps p + 2*(width p * LatinDisc.rate p (bound E)) +
      25 / width p + 2/(3*(n:ℝ)) := by
  have d := wide p
  unfold LatinPhase.allowance ordinaryCost sameCost near bill cost
  rw [show 2/(3*(n:ℝ)) = 2 * (1/(3*(n:ℝ))) by ring]
  generalize 1 / (3*(n:ℝ)) = r
  field_simp
  ring

theorem allowance_rate [Nonempty E] (hp : 5 ≤ p) (hT : Transversal T) :
    width p * LatinPhase.allowance p (symbols E T).card (near E p) (bill E p)
      (LatinDisc.rate p (bound E)) ≤
      (cost E + 29) * (width p * LatinDisc.rate p (bound E)) := by
  let n := (symbols E T).card
  have hc : 1 ≤ (Fintype.card E:ℝ) := by exact_mod_cast (Fintype.card_pos (α := E))
  have hn : width p ≤ 2 * (n:ℝ) := by
    rw [← hT.real_card]
    unfold n
    rw [symbol_count,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) hc) (by norm_num)
  have d := wide p
  have hn' : 0 < (n:ℝ) := by linarith only [d,hn]
  have f : 2 / (3*(n:ℝ)) ≤ 2 * (1/width p) := by
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) d (by linarith only [hn,hn'])
  have e := eps_rate E hp
  have r := (width_inv p).trans e
  have c := mul_le_mul_of_nonneg_left e (cost_nonneg E)
  rw [allowance_eq, show 25 / width p = 25*(1 / width p) by ring]
  change cost E * eps p + _ + _ + 2/(3*(n:ℝ)) ≤ _
  linarith only [f, r, c]

end LatinLaw
end
