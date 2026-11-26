import Solution
import Mathlib.Tactic

/-!
Problem 002, local research checkpoint. The counting lemmas below expose their
incidence hypotheses. The derivation of these hypotheses from a projective
lift or a block automorphism is given in the accompanying mathematical notes.
-/

open Finset
namespace CoverForty

theorem family_lower {n b : ℕ} (hn : 0 < n)
    (blocks : Fin b → Finset (Fin (10*n))) (size : ∀ i, (blocks i).card ≤ 3*n)
    (pairs : ∀ x y, x ≠ y → ∃ i, x ∈ blocks i ∧ y ∈ blocks i) : 15 ≤ b :=
  MillsFourteen.covering_card_lower_bound (by omega) (by omega) blocks size pairs

/-- Integer multiplicity of any incidence pattern in a compressed covering. -/
theorem multiplicity_bound (F : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℕ)
    (total : ∑ T ∈ F, w T = 40)
    (cap : ∀ i, (∑ T ∈ F, if i ∈ T then w T else 0) ≤ 12)
    (meet : ∀ T ∈ F, ∀ U ∈ F, (T ∩ U).Nonempty)
    (T : Finset (Fin 15)) (hT : T ∈ F) :
    40 + (T.card - 1) * w T ≤ 12 * T.card := by
  have nonempty : 0 < T.card := by simpa using card_pos.mpr (meet T hT T hT)
  calc
    40 + (T.card - 1) * w T =
        ∑ U ∈ F, (w U + if U = T then (T.card - 1) * w U else 0) := by
          rw [sum_add_distrib, sum_ite_eq', ite_eq_left hT, total]
    _ ≤ ∑ U ∈ F, (T ∩ U).card * w U := by
          apply sum_le_sum
          intro U hU
          by_cases h : U = T
          · subst U
            simp only [ite_true, inter_self]
            have e : T.card = (T.card - 1) + 1 := by omega
            conv_rhs => lhs; rw [e]
            simp [Nat.add_mul, Nat.add_comm]
          · simp only [ite_eq_right h, Nat.add_zero]
            simpa using Nat.mul_le_mul_right (w U) (card_pos.mpr (meet T hT U hU))
    _ = ∑ i ∈ T, ∑ U ∈ F, if i ∈ U then w U else 0 := by
          rw [sum_comm]
          simp [Finset.sum_ite_mem, Finset.sum_const]
    _ ≤ ∑ _i ∈ T, 12 := sum_le_sum fun i _ => cap i
    _ = _ := by simp [Nat.mul_comm]

theorem three_split_arithmetic (S e : ℕ) (lower : 22 ≤ S)
    (lift : S ≤ 18 ∨ (S ≤ 12 + e ∧ 3*e+40 ≤ 36+S)) : False := by omega

theorem two_split_arithmetic (A B w : ℕ) (need : 28+w ≤ A+B)
    (ha : A ≤ 13 ∨ 2*A ≤ 24+w) (hb : B ≤ 13 ∨ 2*B ≤ 24+w) : False := by omega

theorem orbit_charge (a b c : ℕ) (rank : 4 ≤ a+b+c) (hits : 5 ≤ 3*a+b)
    (shape : a+b+c = 4 → a=3 ∨ b=3 ∨ c=3) : 9 ≤ 3*a+2*b+c := by omega

theorem cyclic_profile_obstruction (a b c : Fin 40 → ℕ)
    (rank : ∀ x, 4 ≤ a x+b x+c x) (hits : ∀ x, 5 ≤ 3*a x+b x)
    (shape : ∀ x, a x+b x+c x = 4 → a x=3 ∨ b x=3 ∨ c x=3)
    (A : ∑ x, a x ≤ 60) (B : ∑ x, b x ≤ 60) (C : ∑ x, c x ≤ 60)
    (pivot : ∃ p, a p=3 ∧ b p=1 ∧ c p=0) : False := by
  obtain ⟨p,ha,hb,hc⟩ := pivot
  have h : (∑ x : Fin 40, (9 + if x=p then 2 else 0 : ℕ)) ≤
      ∑ x, (3*a x+2*b x+c x) := by
    apply sum_le_sum
    intro x _
    by_cases e : x=p
    · subst x; simp [ha,hb,hc]
    · simpa [e] using orbit_charge _ _ _ (rank x) (hits x) (shape x)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true, ← mul_sum] at h
  omega

#print axioms family_lower
#print axioms multiplicity_bound
#print axioms three_split_arithmetic
#print axioms two_split_arithmetic
#print axioms cyclic_profile_obstruction
end CoverForty
