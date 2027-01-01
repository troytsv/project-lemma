import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
Finite rows through a fixed set of labels. The ranks k and t count only
the free positions. Restriction adds a label to A without renaming a row.
-/

namespace SimpleLeave

open Finset

universe u

abbrev Family (α : Type u) := Finset (Finset α)

variable {α : Type u} [DecidableEq α]

def faces (V A : Finset α) (t : ℕ) : Family α :=
  (V.powersetCard (A.card + t)).filter (fun T => A ⊆ T)

def star (C : Family α) (x : α) : Family α :=
  C.filter (fun B => x ∈ B)

def load (C : Family α) (T : Finset α) : ℕ :=
  (C.filter (fun B => T ⊆ B)).card

structure Solves (V A : Finset α) (k t m : ℕ) (E C : Family α) : Prop where
  blocks : C ⊆ faces V A k
  size : C.card = m
  rows : ∀ T ∈ faces V A t, load C T = if T ∈ E then 1 else 0

variable {V A B T : Finset α} {k t m : ℕ} {E C : Family α} {x : α}

theorem mem_faces :
    T ∈ faces V A t ↔ T ⊆ V ∧ A ⊆ T ∧ T.card = A.card + t := by
  simp only [faces, mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

theorem faces_mono (h : B ⊆ V) : faces B A t ⊆ faces V A t := by
  intro T hT
  obtain ⟨hTB, hAT, hc⟩ := mem_faces.mp hT
  exact mem_faces.mpr ⟨hTB.trans h, hAT, hc⟩

theorem card_faces (h : A ⊆ V) (t : ℕ) :
    (faces V A t).card = (V.card - A.card).choose t := by
  unfold faces
  rw [card_filter_powersetCard_subset A V (A.card + t) h (by omega),
      Nat.add_sub_cancel_left]

theorem next_face (hx : x ∉ A) :
    T ∈ faces V (insert x A) t ↔ T ∈ faces V A (t + 1) ∧ x ∈ T := by
  rw [mem_faces, mem_faces, insert_subset_iff, card_insert_of_notMem hx]
  exact ⟨fun ⟨h, h', c⟩ => ⟨⟨h, h'.2, by omega⟩, h'.1⟩,
         fun ⟨⟨h, h', c⟩, h''⟩ => ⟨h, ⟨h'', h'⟩, by omega⟩⟩

theorem load_pos :
    0 < load C T ↔ ∃ B ∈ C, T ⊆ B := by
  unfold load
  rw [card_pos]
  exact ⟨fun ⟨B, h⟩ => ⟨B, mem_filter.mp h⟩,
         fun ⟨B, hB, hTB⟩ => ⟨B, mem_filter.mpr ⟨hB, hTB⟩⟩⟩

theorem Solves.hit (s : Solves V A k t m E C) (hT : T ∈ faces V A t) :
    T ∈ E ↔ ∃ B ∈ C, T ⊆ B := by
  rw [← load_pos, s.rows T hT]
  by_cases h : T ∈ E <;> simp [h]

/-- One omitted point per competing block, with coincidences allowed. -/
private theorem blockers (hAB : A ⊆ B) (C : Family α) :
    (∀ R ∈ C, ¬ B ⊆ R) →
    ∃ S, A ⊆ S ∧ S ⊆ B ∧ S.card ≤ A.card + C.card ∧ ∀ R ∈ C, ¬ S ⊆ R := by
  induction C using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨A, Subset.rfl, hAB, by simp, by simp⟩
  | insert R F hR ih =>
    intro h
    obtain ⟨S, hAS, hSB, hs, hmiss⟩ :=
      ih (fun Q hQ => h Q (mem_insert_of_mem hQ))
    obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp (h R (mem_insert_self R F))
    refine ⟨insert x S, hAS.trans (subset_insert _ _), insert_subset_iff.mpr ⟨hx, hSB⟩,
      ?_, ?_⟩
    · rw [card_insert_of_notMem hR]
      have := card_insert_le x S
      omega
    · intro Q hQ hsub
      rcases mem_insert.mp hQ with rfl | hQ'
      · exact hn (hsub (mem_insert_self _ _))
      · exact hmiss Q hQ' ((subset_insert _ _).trans hsub)

/-- Covers of the anchored rows force the block itself at the exact budget. -/
theorem force_block (hAB : A ⊆ B) (n : ℕ) (room : A.card + C.card ≤ n)
    (fit : n ≤ B.card) (width : ∀ R ∈ C, R.card ≤ B.card)
    (cover : ∀ T, T ⊆ B → A ⊆ T → T.card = n → ∃ R ∈ C, T ⊆ R) :
    B ∈ C := by
  by_contra h
  have miss : ∀ R ∈ C, ¬ B ⊆ R := by
    intro R hR hBR
    have e : B = R := eq_of_subset_of_card_le hBR (width R hR)
    exact h (e.symm ▸ hR)
  obtain ⟨S, hAS, hSB, hs, hmiss⟩ := blockers hAB C miss
  obtain ⟨T, hST, hTB, hc⟩ := exists_subsuperset_card_eq hSB (hs.trans room) fit
  obtain ⟨R, hR, hTR⟩ := cover T hTB (hAS.trans hST) hc
  exact hmiss R hR (hST.trans hTR)

/-- Conditional on a solution, every supported block occurs, even at m = t. -/
theorem Solves.forced (s : Solves V A k t m E C) (ht : t ≤ k) (hm : m ≤ t)
    (hB : B ∈ faces V A k) (supported : faces B A t ⊆ E) : B ∈ C := by
  obtain ⟨hBV, hAB, hc⟩ := mem_faces.mp hB
  refine force_block (C := C) hAB (A.card + t) (by rw [s.size]; omega) (by omega) ?_ ?_
  · intro R hR
    exact ((mem_faces.mp (s.blocks hR)).2.2.trans hc.symm).le
  · intro T hTB hAT c
    have h : T ∈ faces B A t := mem_faces.mpr ⟨hTB, hAT, c⟩
    exact (s.hit (faces_mono hBV h)).mp (supported h)

/-- This formula recovers the family without any ordering on the labels. -/
theorem Solves.recover (s : Solves V A k t m E C) (ht : t ≤ k) (hm : m ≤ t) :
    C = (faces V A k).filter (fun B => faces B A t ⊆ E) := by
  apply Finset.ext
  intro B
  rw [mem_filter]
  constructor
  · intro hB
    refine ⟨s.blocks hB, ?_⟩
    intro T hT
    have hBV := (mem_faces.mp (s.blocks hB)).1
    exact (s.hit (faces_mono hBV hT)).mpr ⟨B, hB, (mem_faces.mp hT).1⟩
  · exact fun h => s.forced ht hm h.1 h.2

theorem unique (ht : t ≤ k) (hm : m ≤ t) {D : Family α}
    (s : Solves V A k t m E C) (u : Solves V A k t m E D) : C = D :=
  (s.recover ht hm).trans (u.recover ht hm).symm

end SimpleLeave
