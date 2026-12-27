module

public import Lemma038.RecWalk
public import Lemma038.RecSmall

@[expose] public section

/-! A uniform gap for a rectangle of shifts outside the order-three plane. -/

namespace AbelianFour.Stability.Recognition
open AbelianTriple

variable {G : Type*} [AddCommGroup G]

private lemma long_axis {a : G} (a0 : a ≠ 0) (a2 : a+a ≠ 0)
    (large : ¬ (a+a+a = 0 ∨ a+a+a+a = 0)) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → d•a ≠ 0 := by
  intro d lo hi
  have ds : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases ds with rfl | rfl | rfl | rfl
  · rwa [one_nsmul]
  · rwa [two_nsmul]
  · change (Nat.succ 2)•a ≠ 0
    rw [succ_nsmul, two_nsmul]
    exact fun h => large (.inl h)
  · change (Nat.succ (Nat.succ 2))•a ≠ 0
    rw [succ_nsmul, succ_nsmul, two_nsmul]
    exact fun h => large (.inr h)

variable [DecidableEq G] {S T : Finset G}

/-- A short block contains at most seven rows. On a long axis
the inward walk counts rows from actual singleton and triple slots. -/
theorem rectangle_singletons (ap : Free S) (ft : Free T) (n : T.card = 4)
    (rect : Rectangle T)
    (off : ¬ ∃ t a b, T = square t a b ∧ Plane a b) :
    S.card ≤ 5 * (layer S T 1).card := by
  obtain ⟨t,a,b,sq,h⟩ := rect
  obtain ⟨a0,b0,_,_,a2,b2⟩ := nondegenerate ft h
  by_cases sa : a+a+a = 0 ∨ a+a+a+a = 0
  · by_cases sb : b+b+b = 0 ∨ b+b+b+b = 0
    · have short := tiny_gap ap ft n sq off sa sb
      have := (singleton_balance ap ft n).1
      omega
    · have sq' : T = square t b a := by
        rw [sq,square,square,add_right_comm t b a]
        exact congrArg (insert t) (Finset.insert_comm _ _ _)
      have h' : Four T t (t+b) (t+a) (t+b+a) := by
        rw [add_right_comm t b a]
        exact h.swap
      exact long_singletons ap ft n sq' h' a0 (long_axis b0 b2 sb)
  · exact long_singletons ap ft n sq h b0 (long_axis a0 a2 sa)

end AbelianFour.Stability.Recognition
