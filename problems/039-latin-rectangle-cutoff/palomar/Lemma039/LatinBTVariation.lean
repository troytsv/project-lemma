module

public import Lemma039.LatinBTCore
public import Lemma039.LatinDiscShifts

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

-- Between jumps the compensated function is constant. At each jump the
-- prescribed zero puts its value halfway between the one-sided limits.
private theorem saw_compensated {u v : ℝ} (h : u ≤ v) :
    saw u + 2*u ≤ saw v + 2*v := by
  have hu := Int.fract_add_floor u
  have hv := Int.fract_add_floor v
  have hf : (⌊u⌋ : ℝ) ≤ (⌊v⌋ : ℝ) := by
    exact_mod_cast (show ⌊u⌋ ≤ ⌊v⌋ from Int.le_floor.mpr ((Int.floor_le u).trans h))
  unfold saw
  by_cases zu : Int.fract u = 0
  · rw [ite_eq_left zu]
    split <;> linarith only [hu, hv, hf, zu, h]
  rw [ite_eq_right zu]
  by_cases zv : Int.fract v = 0
  · rw [ite_eq_left zv]
    have pos := lt_of_le_of_ne (Int.fract_nonneg u) (Ne.symm zu)
    have lt : (⌊u⌋ : ℝ) < (⌊v⌋ : ℝ) := by linarith only [h, hu, hv, zv, pos]
    have ilt : ⌊u⌋ < ⌊v⌋ := by exact_mod_cast lt
    have gap : (⌊u⌋ : ℝ) + 1 ≤ (⌊v⌋ : ℝ) := by
      exact_mod_cast (show ⌊u⌋ + 1 ≤ ⌊v⌋ by omega)
    linarith only [hu, hv, zv, gap]
  rw [ite_eq_right zv]
  linarith only [hu, hv, hf]

theorem saw_tv (p : ℕ) [Fact p.Prime] (x : ℝ) :
    LatinDisc.tv (fun s : ZMod p => (saw (x + LatinPhase.arg s) : ℂ)) ≤ 4 := by
  let f (s : ZMod p) := saw (x + arg s)
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have inc : 0 ≤ (1 : ℝ)/p := by positivity
  have he : Period ((1 : ℝ)/p) (arg (1 : ZMod p)) := by simpa using arg_nat p 1
  have step (s : ZMod p) : |f (s+1) - f s| ≤ f (s+1) - f s + 4/(p:ℝ) := by
    have ha : Period (x + arg s + (1 : ℝ)/p) (x + arg (s+1)) := by
      rw [add_assoc]
      exact (Period.refl x).add (((Period.refl _).add he).trans (arg_add s 1))
    have hc := saw_compensated (le_add_of_nonneg_right inc : x + arg s ≤ _)
    dsimp only [f]
    rw [← saw_period ha, show (4 : ℝ)/p = 4*(1/(p:ℝ)) by ring]
    exact abs_le.mpr ⟨by linarith only [hc], by linarith only [inc]⟩
  have balance : (∑ s : ZMod p, f (s+1)) = ∑ s : ZMod p, f s :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) f
  simp only [LatinDisc.tv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∑ s : ZMod p, (f (s+1) - f s + 4/(p:ℝ)) := sum_le_sum (fun s _ => step s)
    _ = 4 := by
      rw [sum_add_distrib, sum_sub_distrib, balance, sub_self, zero_add,
        sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']

end LatinBetween
end
