module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Span014

/-- The increasing list of all nonnegative lifts of a nonempty cyclic subset. -/
structure Cycle (n : ℕ) [NeZero n] (B : Finset (ZMod n)) where
  point : ℕ → ℕ
  increasing : StrictMono point
  period : ∀ i, point (i + B.card) = point i + n
  member : ∀ i, (point i : ZMod n) ∈ B
  complete : ∀ x : ℕ, (x : ZMod n) ∈ B → ∃ i, point i = x

noncomputable def listCycle {n : ℕ} [NeZero n] (B : Finset (ZMod n))
    (hb : 0 < B.card) : Cycle n B := by
  classical
  let R := B.image ZMod.val
  have hR : R.card = B.card := Finset.card_image_of_injective _ (ZMod.val_injective n)
  let e := R.orderEmbOfFin hR
  have en (i) : e i < n := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (R.orderEmbOfFin_mem hR i)
    exact hx ▸ x.val_lt
  let g (i : ℕ) := e ⟨i % B.card, Nat.mod_lt _ hb⟩ + (i / B.card) * n
  have mono : StrictMono g := by
    intro i j hij
    have hd : i / B.card ≤ j / B.card := Nat.div_le_div_right (Nat.le_of_lt hij)
    by_cases he : i / B.card = j / B.card
    · have hi := Nat.mod_add_div i B.card
      have hj := Nat.mod_add_div j B.card
      rw [he] at hi
      have hr : i % B.card < j % B.card := by omega
      have eh : e ⟨i % B.card, Nat.mod_lt _ hb⟩ < e ⟨j % B.card, Nat.mod_lt _ hb⟩ :=
        e.strictMono hr
      simpa [g, he] using Nat.add_lt_add_right eh ((j / B.card)*n)
    · have hstep : (i / B.card + 1) * n ≤ j / B.card * n :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hstep
      have hlt := en ⟨i % B.card, Nat.mod_lt _ hb⟩
      dsimp [g]
      omega
  refine ⟨g, mono, ?_, ?_, ?_⟩
  · intro i
    simp [g, Nat.add_div_right _ hb, Nat.add_mul]
    omega
  · intro i
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (R.orderEmbOfFin_mem hR
      ⟨i % B.card, Nat.mod_lt _ hb⟩)
    change x.val = e ⟨i % B.card, Nat.mod_lt _ hb⟩ at he
    simpa [g, ← he] using hx
  · intro x hx
    have mem : ((x : ZMod n).val) ∈ R := Finset.mem_image.mpr ⟨_, hx, rfl⟩
    obtain ⟨j,hj⟩ : ∃ j : Fin B.card, e j = (x : ZMod n).val := by
      have hr := R.range_orderEmbOfFin hR
      exact (show (x : ZMod n).val ∈ Set.range e from hr.symm ▸ mem)
    refine ⟨j.val + B.card * (x/n), ?_⟩
    have hd := Nat.mod_add_div x n
    simp [g, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt j.isLt,
      Nat.mod_eq_of_lt j.isLt, hj, ZMod.val_natCast, Nat.mul_comm]
    omega

end Span014
