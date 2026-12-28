module

public import Lemma039.Orders
public import Lemma039.Pricing
public import Lemma039.Mixture

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

theorem genuine_six :
    B 6 = 24 ∧
    rowMean 6 (fun b => beta (theta b ((2,0) : H 6))) = 0 ∧
    ∑ b : H 6, beta (theta b (res 6 (2,0))) = 2/3 := by
  refine ⟨?_,?_,?_⟩
  · have hs : Nat.primeFactors 6 = {2,3} := by
      rw [show 6 = (2:ℕ)*3 by decide, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      simp
    have h : 6 = 1 * ∏ q ∈ Nat.primeFactors 6, q := by rw [hs]; norm_num
    rw [card_factor (by decide : 0 < 6) h,hs]
    norm_num
  · rw [primitive_mean, ite_eq_right (by decide : ((2,0) : H 6) ≠ 0)]
  · rw [whole_residues, show content 6 (2,0) = 2 by decide]
    norm_num

theorem centered_six :
    rowMean 6 (fun b => K b ((1,0) : H 6) (1,0)) = 1/3 ∧
    projection Neg.neg ((1,0) : H 6) (1,0) = 17/36 ∧
    rowMean 6 (fun b => K b 0 0) = 2/3 ∧
    projection Neg.neg (0 : H 6) 0 = 35/36 := by
  have h : (1 : ZMod 6) ≠ -1 := by decide
  rw [K_mean,K_mean,projection,projection,card_H]
  norm_num [delta,h]

def pair5 : Finset (ZMod 5) := {1,2}

theorem pair5_transversal : Transversal pair5 := by
  constructor
  · decide
  · decide

theorem no_double_sign : ¬Transversal ({1,-1} : Finset (ZMod 5)) := by
  intro h
  exact h.neg_notMem (show (1:ZMod 5) ∈ ({1,-1} : Finset (ZMod 5)) by simp) (by simp)

theorem self_opposite_control :
    rowMean 2 (fun b => K b ((1,0) : H 2) (1,0)) = 2/3 ∧
    target (symbols (H 2) pair5).card = 3/8 ∧
    1/3 + (1/3)/width 5 - 2*projection Neg.neg ((1,0) : H 2) (1,0)/(3*width 5) = 7/24 ∧
    (7:ℝ)/24 ≠ target (symbols (H 2) pair5).card := by
  have ha : ((1,0) : H 2) = -(1,0) := by decide
  have hcard : pair5.card = 2 := by decide
  rw [self_opposite_mean _ ha, target, symbol_count, card_H,hcard,projection,card_H,← ha,delta_self]
  norm_num [width]

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem half_turn :
    basicMean pair5 (((2,0) : H 4),1) ((2,0),2) -
      rawSquare 5 ((2,0) : H 4) (2,0) = 1/5 := by
  have ha : ((2,0) : H 4) = -(2,0) := by decide
  rw [basic_line pair5_transversal (by decide : (1:ZMod 5) ∈ pair5),div_one,
    coprime_class_exact (by decide) (by decide) (by decide) (by decide) _ _ (by decide),
    indicator,← ha,delta_self]
  norm_num [width]

/-- Field characteristic divides the modulus. Same-base and different-base
    comparisons miss the coprime simplification in opposite directions. -/
theorem repeated_prime_failure :
    let a : H 25 := (5,0)
    indicator a 0 = 0 ∧
    basicMean pair5 (a,1) (0,2) - rawSquare 5 a 0 = -(1/120) ∧
    basicMean pair5 (a,1) (0,1) - rawSquare 5 a 0 = 1/120 := by
  let a : H 25 := (5,0)
  have ha : a ≠ 0 := by decide
  have hf : times 5 a = 0 := by decide
  have hz : times 5 (0:H 25) = 0 := by decide
  have h₁ := diagonal_class_exact (by decide : 5 ≤ 5) a (0:H 25)
  have h₂ := regular_class_exact (by decide : (2:ZMod 5) ≠ 0) (by decide) (by decide) a (0:H 25)
  change indicator a 0 = 0 ∧ _ ∧ _
  rw [basic_line pair5_transversal (by decide : (1:ZMod 5) ∈ pair5),
    basic_line pair5_transversal (by decide : (1:ZMod 5) ∈ pair5), div_one, div_one]
  norm_num [width,indicator,delta,hf,hz,ha] at h₁ h₂
  refine ⟨by simp [indicator,delta,ha],?_,?_⟩
  · linarith only [h₂]
  · linarith only [h₁]

end LatinPhase
end
