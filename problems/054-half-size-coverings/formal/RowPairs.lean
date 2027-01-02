import HullSize

/-! Eliminate a small family of blocks by following a low-degree choice.
This rules out large imbalances and then eliminates all distant edits. -/

open Finset

namespace BinaryCover
namespace System

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
    [DecidableEq N] {k t s D : ℕ} {F : Finset (Finset P)} (L : System P N)

variable {L} (H : L.Control F k t s D)

include H

theorem loss {T : Finset P} (fr : L.Free T) (size : T.card ≤ 3 * s) :
    64 * (D + 1) * (L.hull T).card ≤ k :=
  L.smallHull H.hp H.hn H.wrong H.space fr size

theorem loss64 {T : Finset P} (fr : L.Free T) (size : T.card ≤ 3 * s) :
    64 * (L.hull T).card ≤ k :=
  (Nat.mul_le_mul_right _ (show 64 ≤ 64 * (D + 1) by omega)).trans (loss H fr size)

theorem escape {A : Finset P} {G : Finset (Finset P)} (few : G.card ≤ D)
    (large : 15 * k ≤ 16 * A.card)
    (gap : 17 * k ≤ 16 * A.card ∨ ∀ B ∈ G, 5 * (A ∩ B).card ≤ 4 * k)
    (cap : ∀ B ∈ G, B.card = k) :
    ∃ T, L.Free T ∧ T ⊆ A ∧ T.card = s ∧ hits G T = 0 := by
  have step (S : Finset P) (fr : L.Free S) (small : S.card < (∅ : Finset P).card + s) :
      0 < (A \ L.hull S).card ∧ ∀ B ∈ G,
        25 * ((A \ L.hull S) ∩ B).card ≤ 24 * (A \ L.hull S).card := by
    rw [card_empty] at small
    have paid := loss64 H fr (by omega)
    have left := card_sdiff_add_card_inter A (L.hull S)
    have rem : (A ∩ L.hull S).card ≤ (L.hull S).card := card_le_card inter_subset_right
    have pos := H.positive
    refine ⟨by omega, ?_⟩
    intro B hb
    rcases gap with high | low
    · have bound : ((A \ L.hull S) ∩ B).card ≤ k :=
        (card_le_card inter_subset_right).trans (cap B hb).le
      omega
    · have bound := low B hb
      have sub : (A \ L.hull S) ∩ B ⊆ A ∩ B := inter_subset_inter sdiff_subset Subset.rfl
      have small' := card_le_card sub
      omega
  obtain ⟨T, free, _, inc, size, bound⟩ :=
    L.advance (G := G) (a := 25) (b := 24) L.empty (empty_subset A) step
  have base : hits G ∅ = G.card := by simp [hits]
  rw [base] at bound
  refine ⟨T, free, inc, by simpa using size, ?_⟩
  have below := (bound.trans (Nat.mul_le_mul_left _ few)).trans_lt
    (show 24 ^ s * D < 25 ^ s by rw [Nat.mul_comm]; exact H.escape)
  by_contra! one
  have h1 := Nat.mul_le_mul_left (25 ^ s) (show 1 ≤ hits G T by omega)
  omega

theorem balanced {z : N × Bit} (hz : z.1 ≠ 0) : 16 * (L.row z).card < 17 * k := by
  by_contra! high
  obtain ⟨T, free, sub, _, zero⟩ := escape H H.edited (by omega) (Or.inl high)
    (fun B h => H.cov.1 B (L.mem_edits.mp h).1)
  obtain ⟨B, hb, inc, alt⟩ := L.capture H.hn (by rw [H.hp]; have := H.strength; omega)
    H.cov hz free sub
  rcases alt with bad | all
  · exact hits_zero.mp zero B bad inc
  have size := (card_le_card all).trans (H.cov.1 B hb).le
  have pos := H.positive
  omega

omit [DecidableEq P] in
theorem twoSides (n : N) : (L.row (n, 0)).card + (L.row (n, 1)).card = 2 * k :=
  (sides (L.val n)).trans H.hp

theorem wide {z : N × Bit} (hz : z.1 ≠ 0) : 15 * k < 16 * (L.row z).card := by
  obtain ⟨n, u⟩ := z
  have big := twoSides H n
  have hi := balanced H (z := (n, 0)) hz
  have lo := balanced H (z := (n, 1)) hz
  rcases (show ∀ u : Bit, u = 0 ∨ u = 1 by decide) u with rfl | rfl <;> omega

end System

end BinaryCover

/-! A block containing more than four fifths of its capacity from one
row cannot contain that much from a second row. -/

open Finset

namespace BinaryCover
namespace System

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
    [DecidableEq N] {k t s D : ℕ} {F : Finset (Finset P)} (L : System P N)

def near (F : Finset (Finset P)) (k : ℕ) (z : N × Bit) :=
  F.filter fun B => 4 * k < 5 * (L.row z ∩ B).card

variable {L} (H : L.Control F k t s D)

include H

theorem meeting {z u : N × Bit} (hz : z.1 ≠ 0) (hu : u.1 ≠ 0) (h : z ≠ u) :
    32 * (L.row z ∩ L.row u).card < 19 * k := by
  classical
  have pos := H.positive
  by_cases he : z.1 = u.1
  · have empty : L.row z ∩ L.row u = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨hzp, hup⟩ := mem_inter.mp hp
      have hz' := L.mem_row.mp hzp
      rw [he] at hz'
      exact h (Prod.ext he (hz'.symm.trans (L.mem_row.mp hup)))
    rw [empty, card_empty]
    omega
  have ln : (z - u).1 ≠ 0 := sub_ne_zero.mpr he
  have h₁ := balanced H hz
  have h₂ := balanced H hu
  have h₃ := balanced H ln
  let A := L.row z
  let B := L.row u
  have val (p : P) : L.val (z - u).1 p = L.val z.1 p - L.val u.1 p := by
    have eq := L.add (z.1 - u.1) u.1 p
    rw [sub_add_cancel] at eq
    exact eq_sub_of_add_eq eq.symm
  have inc : (A ∩ B) ∪ (univ \ (A ∪ B)) ⊆ L.row (z - u) := by
    intro p hp
    rw [L.mem_row, val, Prod.snd_sub]
    rcases mem_union.mp hp with pair | none
    · obtain ⟨a, b⟩ := mem_inter.mp pair
      rw [L.mem_row.mp a, L.mem_row.mp b]
    · have both : p ∉ A ∧ p ∉ B := not_or.mp (mt mem_union.mpr (mem_sdiff.mp none).2)
      have law : ∀ a b c d : Bit, a ≠ b → c ≠ d → a - c = b - d := by decide
      exact law _ _ _ _ (mt L.mem_row.mpr both.1) (mt L.mem_row.mpr both.2)
  have count := card_le_card inc
  have dis : Disjoint (A ∩ B) (univ \ (A ∪ B)) :=
    disjoint_left.mpr fun x h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_union_left _ (mem_inter.mp h₁).1)
  rw [card_union_of_disjoint dis, card_sdiff_of_subset (subset_univ _), card_univ,
    H.hp] at count
  have eq := card_union_add_card_inter A B
  change 16 * A.card < 17 * k at h₁
  change 16 * B.card < 17 * k at h₂
  change 32 * (A ∩ B).card < 19 * k
  omega

theorem apart {z u : N × Bit} (hz : z ∈ indices N) (hu : u ∈ indices N)
    (ne : z ≠ u) : Disjoint (L.near F k z) (L.near F k u) := by
  refine disjoint_left.mpr fun B hB hB' => ?_
  obtain ⟨hb, big⟩ := mem_filter.mp hB
  have big' := (mem_filter.mp hB').2
  have bound := meeting H ((index_iff _).mp hz) ((index_iff _).mp hu) ne
  have sum := card_union_add_card_inter (L.row z ∩ B) (L.row u ∩ B)
  have sub : (L.row z ∩ B) ∪ (L.row u ∩ B) ⊆ B := union_subset inter_subset_right inter_subset_right
  have sub' : (L.row z ∩ B) ∩ (L.row u ∩ B) ⊆ L.row z ∩ L.row u :=
    inter_subset_inter inter_subset_left inter_subset_left
  have lt := (card_le_card sub).trans (H.cov.1 B hb).le
  have le := card_le_card sub'
  omega

theorem packing : ∑ z ∈ indices N, (L.near F k z).card ≤ F.card := by
  classical
  have join : ((indices N).biUnion (L.near F k)) ⊆ F := by
    intro B hb
    obtain ⟨z, _, h⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp h).1
  rw [← card_biUnion]
  · exact card_le_card join
  · exact fun _ hz _ hu h => apart H hz hu h

end System

end BinaryCover

/-! Avoid all distant edits, then count close blocks that remain possible. -/

open Finset

namespace BinaryCover
namespace System

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
    [DecidableEq N] {k t s D : ℕ} {F : Finset (Finset P)} (L : System P N)

def Paid (F : Finset (Finset P)) (k : ℕ) (z : N × Bit) (T : Finset P) : Prop :=
  ∀ U, L.Free U → T ⊆ U → U ⊆ L.row z → 0 < hits (L.near F k z) U

variable {L} (H : L.Control F k t s D) {z : N × Bit}

include H

theorem escapePrefix (hz : z.1 ≠ 0) :
    ∃ T, L.Free T ∧ T ⊆ L.row z ∧ T.card = s ∧ L.Paid F k z T := by
  classical
  let G := L.edits F \ L.near F k z
  have inc : G ⊆ L.edits F := sdiff_subset
  have few := (card_le_card inc).trans H.edited
  have far (B) (hb : B ∈ G) : 5 * (L.row z ∩ B).card ≤ 4 * k := by
    have mem := (L.mem_edits.mp (inc hb)).1
    exact le_of_not_gt fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem, h⟩)
  obtain ⟨T, fr, row, size, none⟩ := escape H few (wide H hz).le (Or.inr far)
    (fun B hb => H.cov.1 B (L.mem_edits.mp (inc hb)).1)
  refine ⟨T, fr, row, size, ?_⟩
  intro U hu sub all
  obtain ⟨B, hb, ub, alt⟩ := L.capture H.hn (by rw [H.hp]; have := H.strength; omega)
    H.cov hz hu all
  apply card_pos.mpr
  refine ⟨B, mem_filter.mpr ⟨?_, ub⟩⟩
  rcases alt with bad | full
  · by_contra outside
    exact hits_zero.mp none _ (mem_sdiff.mpr ⟨bad, outside⟩) (sub.trans ub)
  · apply mem_filter.mpr
    rw [inter_eq_left.mpr full]
    have := wide H hz
    exact ⟨hb, by omega⟩

theorem near_pos (hz : z.1 ≠ 0) : 1 ≤ (L.near F k z).card := by
  obtain ⟨T, fr, inc, _, pay⟩ := escapePrefix H hz
  exact (pay T fr Subset.rfl inc).trans_le (card_filter_le _ _)

/-- When the row's excess dominates the span, a remaining block can
always be eliminated by spending one more choice. -/
theorem retain {T U : Finset P} {j e : ℕ}
    (price : L.Paid F k z T) (row : (L.row z).card = k + e)
    (heavy : k ≤ 32 * (D + 1) * e) (fr : L.Free U) (sub : T ⊆ U)
    (inA : U ⊆ L.row z) (space : U.card + j ≤ 3 * s) :
    j + 1 ≤ hits (L.near F k z) U := by
  induction j generalizing U with
  | zero => exact price U fr sub inA
  | succ j ih =>
    have paid := loss H fr (by omega)
    have pos := H.positive
    have lt : (L.hull U).card < e := by
      by_contra! h
      have too := (Nat.mul_le_mul_left (64 * (D + 1)) h).trans paid
      rw [Nat.mul_assoc] at too heavy
      omega
    obtain ⟨B, hb⟩ := card_pos.mp (price U fr sub inA)
    obtain ⟨hB, ub⟩ := mem_filter.mp hb
    have sz := H.cov.1 B (mem_filter.mp hB).1
    obtain ⟨x, hx, bad⟩ : ∃ x ∈ L.row z, x ∉ B ∪ L.hull U := by
      by_contra! full
      have small := (card_le_card (show L.row z ⊆ B ∪ L.hull U from fun _ h => full _ h)).trans
        (card_union_le _ _)
      omega
    have both := not_or.mp (mt mem_union.mpr bad)
    have lo := ih (L.free_insert fr both.2) (sub.trans (subset_insert _ _)) (insert_subset hx inA)
      (by have := card_insert_le x U; omega)
    have strict : hits (L.near F k z) (insert x U) < hits (L.near F k z) U := by
      apply card_lt_card
      constructor
      · intro C hc
        obtain ⟨cc, c⟩ := mem_filter.mp hc
        exact mem_filter.mpr ⟨cc, (subset_insert x U).trans c⟩
      · intro back
        exact both.1 ((mem_filter.mp (back hb)).2 (mem_insert_self _ _))
    omega

end System

end BinaryCover
