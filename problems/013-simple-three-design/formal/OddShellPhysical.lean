import FourthShell
import OddIntersections

namespace Design16.FourthOrder
open Finset

private abbrev Family := Finset Points

private def layer (F : Family) (Q : Points) (k : ℕ) :=
  F.filter (fun B => (Q ∩ B).card = k)

private theorem row_equation (F : Family) (Q : Points) (hQ : Q.card = 4)
    (m₁ : (∑ B ∈ F, (Q ∩ B).card) = 56)
    (m₂ : (∑ B ∈ F, (Q ∩ B).card.choose 2) = 30) :
    (layer F Q 1).card + 4 = 8 * (layer F Q 4).card + 3 * (layer F Q 3).card := by
  have mem (B : Points) (_ : B ∈ F) : (Q ∩ B).card ∈ range 5 := by
    have h := (card_le_card (inter_subset_left (s₁ := Q) (s₂ := B))).trans_eq hQ
    exact mem_range.mpr (by omega)
  have fibers (f : ℕ → ℕ) : (∑ j ∈ range 5, (layer F Q j).card * f j) =
      ∑ B ∈ F, f (Q ∩ B).card := by
    simpa [layer] using sum_fiberwise_of_maps_to' (s := F) (t := range 5)
      (g := fun B => (Q ∩ B).card) mem f
  have first := (fibers id).trans m₁
  have second := (fibers (fun j => j.choose 2)).trans m₂
  simp [sum_range_succ, Nat.choose] at first second
  omega

/-- A transversal restriction on the blocks through an arbitrary point outside
two disjoint quartets. The two cut conditions involve actual physical blocks. -/
theorem odd_shell_point_cap (F : Family) (Q D : Points) (x : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hq : Q.card = 4) (hd : D.card = 4) (sep : Disjoint Q D)
    (hxq : x ∉ Q) (hxd : x ∉ D)
    (singles : ∀ B ∈ F, (Q ∩ B).card = 1 → (D ∩ B).card = 3)
    (threes : ∀ B ∈ F, (Q ∩ B).card = 3 → (D ∩ B).card = 0) :
    2 * (layer (F.filter (x ∈ ·)) Q 4).card + (layer (F.filter (x ∈ ·)) Q 3).card ≤ 2 := by
  let X := F.filter (x ∈ ·)
  let S := layer X Q 1
  let T := layer X Q 3
  have ssub : S ⊆ X := filter_subset _ _
  have tsub : T ⊆ X := filter_subset _ _
  have separate : Disjoint S T := by
    apply disjoint_left.mpr
    intro B hs ht
    have a := (mem_filter.mp hs).2
    have b := (mem_filter.mp ht).2
    omega
  have cut := double_shell_budget F S T D x sz bal hd hxd ssub tsub
    (fun B h => singles B (mem_filter.mp (ssub h)).1 (mem_filter.mp h).2)
    (fun B h => threes B (mem_filter.mp (tsub h)).1 (mem_filter.mp h).2) separate
  have atx := point_quartet_moments F Q x sz bal hq hxq
  have row := row_equation X Q hq atx.1 atx.2
  have oddCount := odd_intersections_through_point F ⟨sz,bal⟩ Q D x sep hxq hxd
    (show Even Q.card by rw [hq]; decide)
  have eq : (F.filter (fun B => x ∈ B ∧ Odd (B ∩ Q).card ∧ Odd (B ∩ D).card)) = S := by
    ext B
    simp only [S,X,layer,mem_filter]
    rw [inter_comm B Q, inter_comm B D]
    have up := (card_le_card (inter_subset_left (s₁ := Q) (s₂ := B))).trans_eq hq
    constructor
    · rintro ⟨hb, hx, oddQ, oddD⟩
      have cases : (Q ∩ B).card = 1 ∨ (Q ∩ B).card = 3 := by
        obtain ⟨z,hz⟩ := oddQ
        omega
      rcases cases with h | h
      · exact ⟨⟨hb,hx⟩,h⟩
      · rw [threes B hb h] at oddD
        simp at oddD
    · rintro ⟨⟨hb,hx⟩,h⟩
      exact ⟨hb,hx,h ▸ (by decide : Odd 1),singles B hb h ▸ (by decide : Odd 3)⟩
  rw [eq] at oddCount
  obtain ⟨k,hk⟩ := oddCount
  change S.card + 4 = 8 * (layer X Q 4).card + 3 * T.card at row
  change 2 * (layer X Q 4).card + T.card ≤ 2
  omega

end Design16.FourthOrder
