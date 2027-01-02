import RowBudget

/-! Choosing a person outside the current affine span halves the number
of agreeing equations. Work throughout on people, even for repeated labels. -/

open Finset

namespace BinaryCover

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]

structure System (P N : Type) [AddCommGroup N] where
  val : N → P → Bit
  add : ∀ n m p, val (n + m) p = val n p + val m p

namespace System

variable (L : System P N)

def row (z : N × Bit) := side (L.val z.1) z.2

def sol (T : Finset P) := univ.filter fun z => T ⊆ L.row z

def hull (T : Finset P) := univ.filter fun x => ∀ z ∈ L.sol T, x ∈ L.row z

def Free (T : Finset P) := (L.sol T).card * 2 ^ T.card = Fintype.card N * 2

omit [DecidableEq P] [Fintype N] in
theorem mem_row {z : N × Bit} {x : P} : x ∈ L.row z ↔ L.val z.1 x = z.2 := by
  simp [row, side]

theorem mem_sol {z : N × Bit} {T : Finset P} : z ∈ L.sol T ↔ T ⊆ L.row z := by
  simp [sol]

theorem mem_hull {T : Finset P} {x : P} :
    x ∈ L.hull T ↔ ∀ z ∈ L.sol T, x ∈ L.row z := by
  simp [hull]

theorem self_subset (T : Finset P) : T ⊆ L.hull T :=
  fun _ hx => L.mem_hull.mpr fun _ hz => L.mem_sol.mp hz hx

theorem empty : L.Free ∅ := by
  simp [Free, sol, Fintype.card_prod, Bit, ZMod.card]

omit [Fintype P] [DecidableEq P] [Fintype N] in
theorem at_zero (p : P) : L.val 0 p = 0 := by
  have h := L.add 0 0 p
  rw [zero_add] at h
  exact add_left_cancel (show L.val 0 p + L.val 0 p = L.val 0 p + 0 by rw [← h, add_zero])

theorem zero_sol (T : Finset P) : (0, 0) ∈ L.sol T :=
  L.mem_sol.mpr fun x _ => L.mem_row.mpr (L.at_zero x)

theorem free_insert {T : Finset P} {x : P} (h : L.Free T) (hx : x ∉ L.hull T) :
    L.Free (insert x T) := by
  have miss : ¬ ∀ z ∈ L.sol T, x ∈ L.row z := fun all => hx (L.mem_hull.mpr all)
  push Not at miss
  obtain ⟨w, hw, bad⟩ := miss
  have neq : L.val w.1 x ≠ w.2 := fun he => bad (L.mem_row.mpr he)
  have shift (z : N × Bit) (hz : z ∈ L.sol T) : z + w ∈ L.sol T := by
    apply L.mem_sol.mpr
    intro y hy
    apply L.mem_row.mpr
    simp only [Prod.fst_add, Prod.snd_add, L.add,
      L.mem_row.mp (L.mem_sol.mp hz hy), L.mem_row.mp (L.mem_sol.mp hw hy)]
  have toggle (z : N × Bit) : x ∈ L.row (z + w) ↔ x ∉ L.row z := by
    have law : ∀ a b c d : Bit, c ≠ d → (a + c = b + d ↔ a ≠ b) := by decide
    rw [mem_row, mem_row, Prod.fst_add, Prod.snd_add, L.add]
    exact law _ _ _ _ neq
  let Q : N × Bit → Prop := fun z => x ∈ L.row z
  let _ : DecidablePred Q := fun z => inferInstanceAs (Decidable (x ∈ L.row z))
  have eq : ((L.sol T).filter Q).card = ((L.sol T).filter fun z => ¬Q z).card := by
    apply le_antisymm
    · refine card_le_card_of_injOn (· + w) ?_ (fun _ _ _ _ he => add_right_cancel he)
      intro z hz
      obtain ⟨hs, hq⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨shift z hs, fun h' => (toggle z).mp h' hq⟩
    · refine card_le_card_of_injOn (· + w) ?_ (fun _ _ _ _ he => add_right_cancel he)
      intro z hz
      obtain ⟨hs, hq⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨shift z hs, (toggle z).mpr hq⟩
  have split := card_filter_add_card_filter_not (s := L.sol T) Q
  have yes : L.sol (insert x T) = (L.sol T).filter Q := by
    ext z
    rw [mem_sol, mem_filter, mem_sol, insert_subset_iff]
    exact and_comm
  rw [← eq, ← two_mul, ← yes] at split
  have out : x ∉ T := fun ht => hx (L.self_subset T ht)
  unfold Free
  rw [card_insert_of_notMem out, pow_succ', ← Nat.mul_assoc, Nat.mul_comm _ 2, split]
  exact h

end System

end BinaryCover

/-! Continue a prefix within the given row until its affine span is as
large as possible. Any exact block that covers it must contain the row. -/

open Finset

namespace BinaryCover

def Covering {P : Type} (F : Finset (Finset P)) (k t : ℕ) : Prop :=
  (∀ B ∈ F, B.card = k) ∧ ∀ T : Finset P, T.card = t → ∃ B ∈ F, T ⊆ B

namespace System

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
    {k t : ℕ} {F : Finset (Finset P)} (L : System P N)

def Exact (B : Finset P) : Prop := ∃ z : N × Bit, z.1 ≠ 0 ∧ L.row z = B

noncomputable def edits (F : Finset (Finset P)) : Finset (Finset P) := by
  classical
  exact F.filter fun B => ¬L.Exact B

omit [DecidableEq P] [Fintype N] in
theorem mem_edits {B : Finset P} : B ∈ L.edits F ↔ B ∈ F ∧ ¬L.Exact B := by
  classical
  simp [edits]

theorem capture (hn : Fintype.card N = 2 ^ t) (room : t ≤ Fintype.card P)
    (cov : Covering F k t) {z : N × Bit} (hz : z.1 ≠ 0) {T : Finset P}
    (fr : L.Free T) (sub : T ⊆ L.row z) :
    ∃ B ∈ F, T ⊆ B ∧ (B ∈ L.edits F ∨ L.row z ⊆ B) := by
  classical
  let good := (L.row z).powerset.filter fun A => T ⊆ A ∧ L.Free A
  have hT : T ∈ good := mem_filter.mpr ⟨mem_powerset.mpr sub, Subset.rfl, fr⟩
  obtain ⟨A, hA, largest⟩ := exists_max_image good card ⟨T, hT⟩
  obtain ⟨hrow, hTA, hfree⟩ := mem_filter.mp hA
  have hull : L.row z ⊆ L.hull A := by
    intro x hx
    by_contra hbad
    have out : x ∉ A := fun h => hbad (L.self_subset A h)
    have hnew : insert x A ∈ good :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hrow)),
        hTA.trans (subset_insert _ _), L.free_insert hfree hbad⟩
    have h := largest _ hnew
    rw [card_insert_of_notMem out] at h
    omega
  have pair : 2 ≤ (L.sol A).card := by
    have pos : 0 < (L.sol A).card := card_pos.mpr ⟨_, L.zero_sol A⟩
    by_contra! lt
    have one : (L.sol A).card ≤ 1 := by omega
    exact hz (congrArg Prod.fst (card_le_one.mp one _ (L.mem_sol.mpr (mem_powerset.mp hrow))
      _ (L.zero_sol A)))
  have small : A.card ≤ t := by
    unfold Free at hfree
    rw [hn, Nat.mul_comm (2 ^ t)] at hfree
    by_contra! big
    have hpow : 2 ^ t < 2 ^ A.card := Nat.pow_lt_pow_right (by decide) big
    have := (Nat.mul_lt_mul_of_pos_left hpow (show 0 < 2 by decide)).trans_le
      (Nat.mul_le_mul_right _ pair)
    omega
  obtain ⟨W, inc, _, hw⟩ := exists_subsuperset_card_eq (subset_univ A) small
    (by rw [card_univ]; exact room)
  obtain ⟨B, hb, wb⟩ := cov.2 W hw
  have ab := inc.trans wb
  refine ⟨B, hb, hTA.trans ab, ?_⟩
  by_cases exactB : L.Exact B
  · obtain ⟨u, _, rfl⟩ := exactB
    exact Or.inr (fun x hx => L.mem_hull.mp (hull hx) u (L.mem_sol.mpr ab))
  · exact Or.inl (L.mem_edits.mpr ⟨hb, exactB⟩)

end System

end BinaryCover
