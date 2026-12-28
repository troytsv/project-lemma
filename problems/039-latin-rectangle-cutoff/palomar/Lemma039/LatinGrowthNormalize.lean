module

public import Lemma039.LatinOrderedFinite
public import Lemma039.LatinGrowthCoefficients

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinGrowth

variable {E : Type} [Fintype E] [Nonempty E] {m p k N : ℕ} [NeZero m] [Fact p.Prime]
  {T : Finset (ZMod p)}

theorem sizes (hT : Transversal T) (r : Fin k ≃ ↥(rows m T))
    (c : Fin N ≃ ↥(symbols E T)) :
    2*(k:ℝ) = B m * width p ∧ 2*(N:ℝ) = Fintype.card E * width p ∧
    width p ≤ 2*(N:ℝ) ∧ 0 < N := by
  have card := hT.real_card
  have row := LatinRealize.size_eq r
  have sym := LatinRealize.size_eq c
  rw [row_count] at row
  rw [symbol_count] at sym
  have h : 2*(N:ℝ) = Fintype.card E * width p := by
    rw [← sym, Nat.cast_mul, ← card]
    ring
  refine ⟨?_, h, ?_, sym ▸ Nat.mul_pos Fintype.card_pos hT.positive⟩
  · rw [← row, Nat.cast_mul, ← card]
    ring
  · rw [h]
    exact le_mul_of_one_le_left (wide p).le (by exact_mod_cast Fintype.card_pos (α := E))

/-- The empirical tie cost uses the full nonzero width, not half of it. -/
theorem tie_exact (hT : Transversal T) (r : Fin k ≃ ↥(rows m T))
    (c : Fin N ≃ ↥(symbols E T)) :
    (k:ℝ) * (Fintype.card E : ℝ)^2 / (2 * (N:ℝ)^2) = (B m:ℝ) / width p := by
  obtain ⟨kr,nr,_,_⟩ := sizes hT r c
  have a : (k:ℝ) = (B m:ℝ) * width p/2 := by linarith only [kr]
  have b : (N:ℝ) = (Fintype.card E:ℝ) * width p/2 := by linarith only [nr]
  have h := wide p
  have h' : 0 < (Fintype.card E:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [a,b]
  field_simp

/-- Non-strict normalization of the pointwise bound returned by at_law. -/
theorem normalize (hT : Transversal T) (r : Fin k ≃ ↥(rows m T))
    (c : Fin N ≃ ↥(symbols E T)) (P : LatinGrid.Layout k N) {J a : ℝ}
    (h : (LatinGrid.raw P : ℝ) ≤ (N:ℝ)^3 * J +
      (k:ℝ)*N*(Fintype.card E:ℝ)^2/2 +
      2*LatinOrdered.drift E*Real.sqrt k*(N.choose 2))
    (hj : |J - a| ≤ LatinLaw.factor E m * (width p * LatinDisc.rate p (LatinLaw.bound E))) :
    (LatinGrid.raw P : ℝ) / (N:ℝ)^3 ≤ a +
      7000*LatinLaw.factor E m*(LatinLaw.bound E)^3*(LatinDisc.levels p)^3 /
        Real.sqrt (width p) +
      (B m:ℝ) / width p +
      LatinOrdered.drift E*Real.sqrt k*((N:ℝ)-1)/(N:ℝ)^2 := by
  have hn := (sizes hT r c).2.2.2
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hc : (N.choose 2 : ℝ) = ((N:ℝ)-1) * N / 2 := by
    have v := Nat.descFactorial_eq_factorial_mul_choose N 2
    rw [Nat.factorial_two, Nat.descFactorial_succ N 1, Nat.descFactorial_one] at v
    have u := congrArg (fun x : ℕ => (x:ℝ)) v
    simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ N from hn), Nat.cast_one, Nat.cast_ofNat] at u
    linarith only [u]
  have e : LatinLaw.factor E m * (width p * LatinDisc.rate p (LatinLaw.bound E)) =
      7000*LatinLaw.factor E m*(LatinLaw.bound E)^3*(LatinDisc.levels p)^3 /
        Real.sqrt (width p) := by
    have := wide p
    unfold LatinDisc.rate
    field_simp
  refine (div_le_div_of_nonneg_right h (pow_pos hn' 3).le).trans ?_
  rw [← tie_exact hT r c, ← e]
  calc
    _ = J + (k:ℝ)*(Fintype.card E:ℝ)^2/(2*(N:ℝ)^2) +
        LatinOrdered.drift E*Real.sqrt k*((N:ℝ)-1)/(N:ℝ)^2 := by
      rw [hc]
      field_simp [hn'.ne']
    _ ≤ _ := by linarith only [(abs_le.mp hj).2]

end LatinGrowth
end
