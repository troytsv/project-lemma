module

public import Petersen016.Proof.CharacterArithmetic
public import Petersen016.Proof.BoundedStep
public import Petersen016.Proof.FiniteCoverage
public import Petersen016.Proof.EvenStep

@[expose] public section

namespace PetersenGap.Classification
open Character Certificates

/-- The formerly open branch of Sundarrajan and Murugan's Conjecture 4.1. -/
theorem nonbipartite {n k : ℕ} (hk : 0<k) (hn : 2*k<n)
    (hp : Odd n ∨ Even k) (h31 : (n,k) ≠ (3,1)) (h62 : (n,k) ≠ (6,2)) :
    IsLeast {q : ℕ | HasGapLabeling (petersen n k) q} 3 := by
  refine ⟨?_,?_⟩
  · by_cases step : k=2
    · subst k
      exact step_two n hn (fun h => h62 (by simp [h]))
    by_cases diagonal : n=2*k+1
    · subst n
      apply diagonal_transfer hk
      have h : k ≠ 1 := by rintro rfl; exact h31 rfl
      exact step_two _ (by omega) (by omega)
    by_cases large : 90≤n
    · apply from_character hk hn
      by_cases K : 12≤k
      · exact large_order large K hn diagonal
      · exact bounded_step large hk (by omega) step
    exact finite_upper (by omega) hk hn step diagonal hp
  · intro q hq
    by_contra! hlt
    rcases hp with odd|even
    · exact odd_no_atMost_two hk hn odd (by omega) hq
    · exact evenStep_noTwo hk hn even (by omega) hq

end PetersenGap.Classification

