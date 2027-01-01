import Anchored
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Two applications of counting slots. The first makes every point bound
tight. The second turns support of the input into exact row counts.
-/

namespace SimpleLeave

open Finset

universe u v

private theorem incidence {β : Type v} {γ : Type u} (U : Finset β) (D : Finset γ)
    (p : β → γ → Prop) [∀ i B, Decidable (p i B)] (n : ℕ)
    (h : ∀ B ∈ D, (U.filter (fun i => p i B)).card = n) :
    (∑ i ∈ U, (D.filter (fun B => p i B)).card) = D.card * n := by
  calc
    _ = ∑ B ∈ D, (U.filter (fun i => p i B)).card := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = _ := sum_const_nat h

variable {α : Type u} [DecidableEq α] {V A H : Finset α} {k t m : ℕ}
  {E P C : Family α}

theorem count_points (hc : C ⊆ faces V A k) :
    (∑ x ∈ V \ A, (star C x).card) = C.card * k := by
  refine incidence (V \ A) C (fun x B => x ∈ B) k ?_
  intro B hB
  obtain ⟨hBV, hAB, hb⟩ := mem_faces.mp (hc hB)
  have e : ((V \ A).filter (fun x => x ∈ B)) = B \ A := by
    ext x
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hBV h.1, h.2⟩, h.1⟩⟩
  rw [e, card_sdiff_of_subset hAB, hb, Nat.add_sub_cancel_left]

theorem count_rows (hc : C ⊆ faces V A k) (t : ℕ) :
    (∑ T ∈ faces V A t, load C T) = C.card * k.choose t := by
  refine incidence (faces V A t) C (fun T B => T ⊆ B) (k.choose t) ?_
  intro B hB
  obtain ⟨hBV, hAB, hb⟩ := mem_faces.mp (hc hB)
  have e : ((faces V A t).filter (fun T => T ⊆ B)) = faces B A t := by
    ext T
    rw [mem_filter]
    constructor
    · rintro ⟨h, hTB⟩
      exact mem_faces.mpr ⟨hTB, (mem_faces.mp h).2⟩
    · intro h
      exact ⟨faces_mono hBV h, (mem_faces.mp h).1⟩
  rw [e, card_faces hAB, hb, Nat.add_sub_cancel_left]

theorem saturated (hc : C ⊆ faces V A (k + 1)) (cs : C.card = m)
    (he : E ⊆ faces V A (t + 1)) (mass : E.card = m * (k + 1).choose (t + 1))
    (cap : ∀ x ∈ V \ A, (star C x).card * k.choose t ≤ (star E x).card) :
    ∀ x ∈ V \ A, (star C x).card * k.choose t = (star E x).card := by
  apply (sum_eq_sum_iff_of_le cap).mp
  rw [← sum_mul, count_points hc, count_points he, cs, mass,
      Nat.mul_assoc, Nat.add_one_mul_choose_eq, Nat.mul_assoc]

theorem exact_rows (hc : C ⊆ faces V A k) (cs : C.card = m)
    (he : E ⊆ faces V A t) (mass : E.card = m * k.choose t)
    (cov : ∀ T ∈ E, ∃ B ∈ C, T ⊆ B) : Solves V A k t m E C := by
  have lo : ∀ T ∈ faces V A t, (if T ∈ E then 1 else 0) ≤ load C T := by
    intro T _
    by_cases h : T ∈ E
    · rw [ite_eq_left h]
      exact load_pos.mpr (cov T h)
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  have inp : ((faces V A t).filter (fun T => T ∈ E)) = E := by
    ext T
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨he h, h⟩⟩
  have eq : (∑ T ∈ faces V A t, if T ∈ E then 1 else 0) =
      ∑ T ∈ faces V A t, load C T := by
    rw [← sum_filter, inp, ← card_eq_sum_ones, count_rows hc, mass, cs]
  exact ⟨hc, cs, fun T hT => ((sum_eq_sum_iff_of_le lo).mp eq T hT).symm⟩

/-- If any row remains uncovered, H has fewer than k+1 free labels.
The entire deficit then costs strictly less than one block. -/
theorem enough_candidates (ht : t ≤ k) (ha : A ⊆ H)
    (he : E ⊆ faces V A (t + 1)) (mass : E.card = m * (k + 1).choose (t + 1))
    (hp : P ⊆ faces V A (k + 1)) (full : faces H A (k + 1) ⊆ P)
    (cov : ∀ T ∈ E, ¬ T ⊆ H → ∃ B ∈ P, T ⊆ B) :
    m ≤ P.card := by
  let S := P.biUnion (fun B => faces B A (t + 1))
  have cap : S.card ≤ P.card * (k + 1).choose (t + 1) := by
    refine card_biUnion_le_card_mul P (fun B => faces B A (t + 1)) _ ?_
    intro B hB
    obtain ⟨_, hAB, hb⟩ := mem_faces.mp (hp hB)
    apply le_of_eq
    rw [card_faces hAB, hb, Nat.add_sub_cancel_left]
  have outside : ∀ T ∈ E \ S, ∀ B ∈ P, ¬ T ⊆ B := by
    intro T hT B hB hTB
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hT
    exact hout (mem_biUnion.mpr ⟨B, hB, mem_faces.mpr ⟨hTB, (mem_faces.mp (he hin)).2⟩⟩)
  have remnant : E \ S ⊆ faces H A (t + 1) := by
    intro T hT
    have hin := (mem_sdiff.mp hT).1
    refine mem_faces.mpr ⟨?_, (mem_faces.mp (he hin)).2⟩
    by_contra hn
    obtain ⟨B, hB, hTB⟩ := cov T hin hn
    exact outside T hT B hB hTB
  by_contra hn
  have gain := Nat.mul_le_mul_right ((k + 1).choose (t + 1))
    (show P.card + 1 ≤ m by omega)
  rw [Nat.add_mul, Nat.one_mul, ← mass] at gain
  have deficit : (k + 1).choose (t + 1) ≤ (E \ S).card := by
    have count : E.card ≤ (E \ S).card + S.card := card_le_card_sdiff_add_card
    omega
  have positive : 0 < (k + 1).choose (t + 1) := Nat.choose_pos (by omega)
  obtain ⟨T, hT⟩ := card_pos.mp (positive.trans_le deficit)
  obtain ⟨hTH, hAT, htc⟩ := mem_faces.mp (remnant hT)
  by_cases large : A.card + (k + 1) ≤ H.card
  · obtain ⟨B, hTB, hBH, hb⟩ := exists_subsuperset_card_eq hTH (by omega) large
    exact outside T hT B (full (mem_faces.mpr ⟨hBH, hAT.trans hTB, hb⟩)) hTB
  · have low := deficit.trans (card_le_card remnant)
    rw [card_faces ha, Nat.choose_succ_succ'] at low
    have upper : (H.card - A.card).choose (t + 1) ≤ k.choose (t + 1) :=
      Nat.choose_le_choose _ (by omega)
    have pos : 0 < k.choose t := Nat.choose_pos ht
    omega

end SimpleLeave
