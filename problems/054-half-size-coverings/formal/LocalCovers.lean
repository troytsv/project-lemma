import HalfBlocks
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic

/-! Give each point of a small cover a chunk of people. Include any unassigned
people in every block. -/

open Finset

namespace BinaryCover

theorem inflate {n a t w k N : ℕ} (hn : 0 < n) (ht : t ≤ n)
    (space : n * w ≤ k + (n - a) * w)
    (hs : Serves (univ : Finset (Fin n)) a t N) :
    Bound (k + (n - a) * w) k t N := by
  classical
  intro X U hU
  obtain ⟨e⟩ : Nonempty ((Fin n × Fin w) ↪ U) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_prod, hU] using space)
  let f : Fin n × Fin w → X := fun y => e y
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let index := Function.extend f Prod.fst (fun _ => (⟨0, hn⟩ : Fin n))
  have hi (y) : index (f y) = y.1 := hf.extend_apply _ _ y
  let omitSet (B : Finset (Fin n)) := ((univ \ B) ×ˢ (univ : Finset (Fin w))).image f
  have inside (B) : omitSet B ⊆ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact (e y).property
  obtain ⟨A, sz, blocks, cov⟩ := hs
  refine ⟨A.image (fun B => U \ omitSet B), card_image_le.trans sz, ?_, ?_⟩
  · intro D hD
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hD
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset (inside B), hU]
    unfold omitSet
    rw [card_image_of_injective _ hf, card_product, card_sdiff_of_subset (subset_univ B),
      (blocks B hB).2, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
      Nat.add_sub_cancel]
  · intro T hT htT
    obtain ⟨S, hS, _, hsize⟩ := exists_subsuperset_card_eq (subset_univ (T.image index))
      (card_image_le.trans htT.le) (by simpa using ht)
    obtain ⟨B, hB, sub⟩ := cov S (subset_univ _) hsize
    refine ⟨U \ omitSet B, mem_image.mpr ⟨B, hB, rfl⟩, ?_⟩
    intro x hx
    refine mem_sdiff.mpr ⟨hT hx, ?_⟩
    intro hm
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    have hs' := sub (hS (mem_image_of_mem index hx))
    rw [hi] at hs'
    exact (mem_sdiff.mp (mem_product.mp hy).1).2 hs'

/-- The t+1 ways to miss one of t+1 disjoint chunks. -/
theorem omitOne {t w k : ℕ} (h : t * w ≤ k) : Bound (k + w) k t (1 + t) := by
  have small : Serves (univ : Finset (Fin (t + 1))) t t (1 + t) := by
    refine ⟨univ.powersetCard t, ?_, ?_, ?_⟩
    · simp [card_powersetCard, Nat.choose_succ_self_right, Nat.add_comm]
    · exact fun _ hB => mem_powersetCard.mp hB
    · exact fun T hu hc => ⟨T, mem_powersetCard.mpr ⟨hu, hc⟩, Subset.rfl⟩
  have hs : (t + 1) * w ≤ k + (t + 1 - t) * w := by
    simpa [Nat.succ_mul] using Nat.add_le_add_right h w
  intro X U hU
  exact inflate (by omega) (by omega) hs small U (by simpa using hU)

end BinaryCover

/-! Joining two components in which every block misses the same number
of people raises the sum of the strengths by one. -/

open Finset

namespace BinaryCover

variable {w a b t u h j : ℕ}

private theorem extendBlocks {X : Type} [DecidableEq X] {U V : Finset X}
    (sub : V ⊆ U) (hv : V.card = a + w) (ht : t ≤ a + w) (H : Serves V a t h) :
    ∃ A : Finset (Finset X), A.card ≤ h ∧ (∀ B ∈ A, B ⊆ U ∧ B.card = U.card - w) ∧
      ∀ T ⊆ U, (T ∩ V).card ≤ t → ∃ B ∈ A, T ⊆ B := by
  obtain ⟨R, size, spec, cov⟩ := H
  refine ⟨R.image (fun B => U \ (V \ B)), card_image_le.trans size, ?_, ?_⟩
  · intro B hb
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hb
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset (sdiff_subset.trans sub), card_sdiff_of_subset (spec C hc).1,
      hv, (spec C hc).2, Nat.add_sub_cancel_left]
  · intro T hT small
    obtain ⟨W, inc, wsub, hw⟩ := exists_subsuperset_card_eq inter_subset_right
      small (by omega)
    obtain ⟨B, hb, wi⟩ := cov W wsub hw
    refine ⟨_, mem_image.mpr ⟨B, hb, rfl⟩, ?_⟩
    intro x hx
    exact mem_sdiff.mpr ⟨hT hx, fun hbad =>
      (mem_sdiff.mp hbad).2 (wi (inc (mem_inter.mpr ⟨hx, (mem_sdiff.mp hbad).1⟩)))⟩

theorem join (ht : t ≤ a + w) (hu : u ≤ b + w)
    (H : Bound (a + w) a t h) (J : Bound (b + w) b u j) :
    Bound (a + b + w + w) (a + b + w) (t + u + 1) (h + j) := by
  classical
  intro X U hU
  obtain ⟨V, sub, hv⟩ := exists_subset_card_eq (s := U) (n := a + w) (by omega)
  have hw : (U \ V).card = b + w := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨A, sa, fa, ha⟩ := extendBlocks sub hv ht (H V hv)
  obtain ⟨B, sb, fb, hb⟩ := extendBlocks sdiff_subset hw hu (J _ hw)
  have sz : U.card - w = a + b + w := by omega
  refine ⟨A ∪ B, (card_union_le A B).trans (Nat.add_le_add sa sb), ?_, ?_⟩
  · intro C hc
    rw [← sz]
    exact (mem_union.mp hc).elim (fa C) (fb C)
  · intro T hs hT
    by_cases small : (T ∩ V).card ≤ t
    · obtain ⟨C, hc, inc⟩ := ha T hs small
      exact ⟨C, mem_union_left _ hc, inc⟩
    · have eq : T ∩ (U \ V) = T \ V := by
        ext x
        simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs h.1, h.2⟩⟩
      have total := card_sdiff_add_card_inter T V
      obtain ⟨C, hc, inc⟩ := hb T hs (by rw [eq]; omega)
      exact ⟨C, mem_union_right _ hc, inc⟩

end BinaryCover

/-! A 29-block local cover using edges and complements of the seven lines
of the plane of order two. -/

open Finset

namespace BinaryCover

private def line (i : Fin 7) : Finset (Fin 7) := {i, i + 1, i + 3}

private theorem fano : Serves (univ : Finset (Fin 7)) 3 2 7 := by
  have size : ∀ i, (line i).card = 3 := by decide
  have pairs : ∀ x y : Fin 7, ∃ i, x ∈ line i ∧ y ∈ line i := by decide
  refine ⟨univ.image line, card_image_le.trans (by simp), ?_, ?_⟩
  · intro B hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact ⟨subset_univ _, size _⟩
  · intro T _ hT
    obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp hT
    obtain ⟨i, hx, hy⟩ := pairs x y
    exact ⟨line i, mem_image_of_mem line (mem_univ _), insert_subset hx (singleton_subset_iff.mpr hy)⟩

private theorem complete (n a : ℕ) :
    Serves (univ : Finset (Fin n)) a a (n.choose a) := by
  refine ⟨univ.powersetCard a, by simp [card_powersetCard], ?_, ?_⟩
  · exact fun _ h => mem_powersetCard.mp h
  · exact fun T sub ht => ⟨T, mem_powersetCard.mpr ⟨sub, ht⟩, Subset.rfl⟩

theorem repair {b : ℕ} (hb : 0 < b) :
    Bound (36 * b) (32 * b) 13 29 := by
  have tri : Bound (2*b + 4*b) (2*b) 1 3 := by
    intro X U hu
    exact inflate (w := 2*b) (k := 2*b) (by decide) (by decide) (by omega)
      (complete 3 1) U (by omega)
  have four : Bound (4*b + 4*b) (4*b) 2 6 := by
    intro X U hu
    exact inflate (w := 2*b) (k := 4*b) (by decide) (by decide) (by omega)
      (complete 4 2) U (by omega)
  have seven : Bound (3*b + 4*b) (3*b) 2 7 := by
    intro X U hu
    exact inflate (w := b) (k := 3*b) (by decide) (by decide) (by omega)
      fano U (by omega)
  intro X U hu
  have h : Bound (4*b + 3*b + 4*b + 4*b) (4*b + 3*b + 4*b) 5 13 :=
    join (by omega) (by omega) four seven
  have j : Bound (26*b + 4*b) (26*b) 11 26 := by
    intro Y V hv
    have hj := join (by omega) (by omega) h h V (by omega)
    rw [show 4*b + 3*b + 4*b + (4*b + 3*b + 4*b) + 4*b = 26*b by omega] at hj
    exact hj
  have hj := join (by omega) (by omega) tri j U (by omega)
  rw [show 2*b + 26*b + 4*b = 32*b by omega] at hj
  exact hj

end BinaryCover
