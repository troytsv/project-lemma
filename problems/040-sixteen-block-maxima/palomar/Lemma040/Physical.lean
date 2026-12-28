module

public import Lemma040.Closed

@[expose] public section

namespace Cov

/-- All nominal rows are pairwise distinct, have exactly four of the sixteen
    labels, and meet every other row including the zero-weight rows. -/
def Family (A : List Nat) : Prop :=
  Rows A ∧ (∀ a ∈ A, Four a) ∧ ∀ a ∈ A, ∀ b ∈ A, Meets a b

def ok (A : List Nat) : Bool :=
  decide A.Nodup && A.all (fun x =>
    decide (x < 65536) && (count 16 x == 4 && A.all (fun y => x &&& y != 0)))

theorem meet_of_ne {x y : Nat} (lt : x < 2^16) (h : x &&& y ≠ 0) : Meets x y := by
  apply Classical.byContradiction
  intro no
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro both
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp both
  by_cases hi : i < 16
  · exact no ⟨i, hi, hx, hy⟩
  have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt le)] at hx
  contradiction

theorem ok_family {A : List Nat} (h : ok A = true) : Family A := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
             bne_iff_ne] at h
  exact ⟨⟨h.1, fun a ha => (h.2 a ha).1⟩,
    fun a ha => ⟨(h.2 a ha).1, (h.2 a ha).2.1⟩,
    fun a ha b hb => meet_of_ne (h.2 a ha).1 ((h.2 a ha).2.2 b hb)⟩

def inputs (B : List Nat) (Z : List (List Nat)) : Bool :=
  ok B && Z.all (fun T => ok T && T.length == B.length + 1)

open Std Lean.Grind

/-- One transition. Strict at the lower levels and inclusive at the higher ones.
    The caller starts with any relabelled copy, in any row order. -/
def Case (closed : Bool) (P Q : Nat) (B : List Nat) (Z : List (List Nat)) : Prop :=
  Family B ∧ (∀ T ∈ Z, Family T ∧ T.length = B.length + 1) ∧
  ∀ A, Rows A → Renamed A B → ∀ x, Good A x →
  ∀ (M : Type) [NatModule M] [LE M] [IsPreorder M] [OrderedAdd M] [LT M] [LawfulOrderLT M]
    (w : Nat → M) (s : M),
    (∀ y ∈ x :: A, 0 ≤ w y) → 0 < s →
    (∀ y ∈ x :: A, ((x :: A).map (fun z => coeff y z • w z)).sum ≤ (3 : Nat) • s) →
    (if closed then P • s ≤ Q • ((x :: A).map w).sum
     else P • s < Q • ((x :: A).map w).sum) →
    ∃ T ∈ Z, Renamed (x :: A) T

theorem lift_case {p q P Q B Z} {closed : Bool}
    (h : Routes p q B Z) (ix : inputs B Z = true)
    (exact : if closed then Q*p < q*P else (p = P ∧ q = Q)) : Case closed P Q B Z := by
  simp only [inputs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ix
  have valid := ok_family ix.1
  refine ⟨valid, fun T ht => ⟨ok_family (ix.2 T ht).1, (ix.2 T ht).2⟩, ?_⟩
  intro A ha r x g M inst le pre add lt llt w s hw hs rows premise
  cases closed
  · simp only [Bool.false_eq_true, ite_false] at exact premise
    obtain ⟨rfl, rfl⟩ := exact
    exact h.fromCopy r ha valid.1 x g w s hw (Preorder.le_of_lt hs) rows premise
  · simp only [ite_true] at exact premise
    exact h.fromCopyGE exact r ha valid.1 x g w s hw hs rows premise

end Cov
