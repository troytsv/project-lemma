import LatinLawContract

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinLaw.Checks

theorem regular_five : (regular 5).card = 2 ∧ width 5 = 4 ∧
    ((regular 5).card : ℝ) ≠ width 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [regular_count (le_refl 5),width]
  norm_num

theorem two_at_zero :
    aliasPrice (fun _ : Bool => (0 : H 2)) = (1:ℝ)/2 := by
  have b : B 2 = 3 := by decide
  rw [aliasPrice,b]
  norm_num [Fintype.sum_bool,collision_bit]

/-- The noninjective conclusion has live large-prime inputs, actual
    transversals, and a strictly positive population charge. -/
theorem live (M : ℕ) :
    ∃ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩; M ≤ p ∧
      ∃ (T : Finset (ZMod p)) (μ : Law (Bool × Bool)), Transversal T ∧ ExactWeights μ ∧
        (3:ℝ)/8 < Literal.actual μ (fun _ : Bool => (0 : H 2)) (maps p id) T ∧
        Literal.actual μ (fun _ : Bool => (0 : H 2)) (maps p id) T < (5:ℝ)/8 := by
  obtain ⟨N,hN,h⟩ := limit_read Bool 2 (1/8) (by norm_num)
  obtain ⟨p,hp,pri⟩ := Nat.exists_infinite_primes (max M N)
  obtain ⟨m,n⟩ := max_le_iff.mp hp
  let _ : Fact p.Prime := ⟨pri⟩
  obtain ⟨T,t⟩ := exists_transversal (hN.trans n)
  obtain ⟨μ,rat,u⟩ := h p n id (fun _ => rfl) (fun _ => 0) (fun _ => (neg_zero).symm)
  refine ⟨p,pri,m,T,μ,t,rat,?_⟩
  have d := u T t
  rw [two_at_zero,abs_lt] at d
  constructor <;> linarith only [d.1,d.2]

theorem singleton_price :
    aliasPrice (fun _ : Unit => (0 : H 1)) = 0 :=
  no_alias (fun _ _ _ => Subsingleton.elim _ _)

end LatinLaw.Checks
end
