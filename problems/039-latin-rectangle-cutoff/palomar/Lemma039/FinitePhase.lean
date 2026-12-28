module

public import Lemma039.Population
public import Lemma039.LatinPhasePhysical
public import Lemma039.Credit

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {m p : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}

theorem full_product (m : ℕ) [NeZero m] (hT : Transversal T) :
    ((rows m T).card:ℝ) / (symbols (H m) T).card =
      ∏ q ∈ m.primeFactors, (1 - 1/(q:ℝ)^2) := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have ht : (T.card:ℝ) ≠ 0 := by exact_mod_cast hT.positive.ne'
  rw [row_count, symbol_count, card_H,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    B_product (NeZero.pos m)]
  field_simp

/-- The first three assertions describe the actual finite construction.
    Only the midpoint estimate is conditional on the input error bounds.
    There is no asymptotic or Latin completion assertion. -/
theorem finite_phase (m : ℕ) [NeZero m] (hp : 5 ≤ p) :
    ∃ T : Finset (ZMod p), Transversal T ∧
    ((rows m T).card:ℝ) / (symbols (H m) T).card =
      (∏ q ∈ m.primeFactors, (1 - 1/(q:ℝ)^2)) ∧
    (∀ a c : H m, 1/3 + rowMean m (fun b => K b a c) / width p -
      2*projection Neg.neg a c/(3*width p) = target (symbols (H m) T).card) ∧
    (∀ a c : H m, ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      (width p)^2 * (basicMean T (a,x) (c,y) - rawSquare p a c) =
      p*indicator a c - indicator (times p a) (times p c)/p) ∧
    ∀ (I : Type) [Fintype I] (μ : Law I) (g : I → H m → ℝ → ℝ) (ρ u v : ℝ),
      Estimates p Neg.neg (id : H m → H m) μ g ρ u v →
      midBill μ id g T ≤ ((rows m T).card:ℝ)/2 *
        allowance p (symbols (H m) T).card ρ u v := by
  obtain ⟨T,hT⟩ := exists_transversal hp
  refine ⟨T,hT,full_product m hT,full_cancellation hT,?_,?_⟩
  · intro a c x hx y hy hne
    obtain ⟨h₀,h₁,hn⟩ := hT.ratio hx hy hne
    rw [basic_line hT hx]
    exact regular_class_exact h₀ h₁ hn a c
  · intro I _ μ g ρ u v h
    exact full_bill hp hT h

end LatinPhase
end
