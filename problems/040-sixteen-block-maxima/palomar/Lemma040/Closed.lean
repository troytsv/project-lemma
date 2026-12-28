module

public import Lemma040.Transport

@[expose] public section

namespace Cov

open Std Lean.Grind Lean.Grind.NatModule Lean.Grind.OrderedAdd

theorem Routes.scale {p q A B} (routes : Routes p q A B) (k : Nat) :
    Routes (k*p) (k*q) A B := by
  intro x g
  rcases routes x g with ⟨d, ys, h⟩ | yes
  · refine Or.inl ⟨d, ys, ?_⟩
    simp only [dual, Bool.and_eq_true_iff, decide_eq_true_eq] at h ⊢
    have v := Nat.mul_le_mul_left k h.2.2.1
    rw [← Nat.mul_assoc k, ← Nat.mul_assoc k, Nat.mul_comm k 3,
      Nat.mul_assoc 3 k q, ← Nat.mul_assoc k p] at v
    exact ⟨h.1,h.2.1,v,h.2.2.2⟩
  exact Or.inr yes

/-- The upper tables use an inclusive threshold P/Q. Every excluded family
    is bounded by p/q strictly below it. This statement requires positive
    capacity and never cancels a scalar in a partially ordered monoid. -/
theorem Routes.fromCopyGE {p q P Q : Nat} {A B Z} (proof : Routes p q B Z)
    (gap : Q*p < q*P)
    (r : Renamed A B) (ha : Rows A) (hb : Rows B)
    {M : Type u} [NatModule M] [LE M] [IsPreorder M] [OrderedAdd M]
    [LT M] [LawfulOrderLT M]
    (x : Nat) (gx : Good A x) (w : Nat → M) (s : M)
    (hw : ∀ y ∈ x :: A, 0 ≤ w y) (hs : 0 < s)
    (rows : ∀ y ∈ x :: A, ((x :: A).map (fun z => coeff y z • w z)).sum ≤ (3 : Nat) • s)
    (high : P • s ≤ Q • ((x :: A).map w).sum) : ∃ T ∈ Z, Renamed (x :: A) T := by
  apply (proof.scale Q).fromCopy r ha hb x gx w s hw (Preorder.le_of_lt hs) rows
  have step : (Q*p) • s < (q*P) • s := by
    have pos : 0 < (q*P - Q*p) • s := (nsmul_pos_iff hs).mpr (Nat.sub_pos_of_lt gap)
    have h := (add_lt_right_iff ((Q*p) • s)).mp pos
    rw [AddCommMonoid.add_zero, ← add_nsmul, Nat.add_sub_of_le (Nat.le_of_lt gap)] at h
    exact h
  apply Preorder.lt_of_lt_of_le step
  rw [Nat.mul_comm Q q, mul_nsmul, mul_nsmul]
  exact nsmul_le_nsmul high

end Cov
