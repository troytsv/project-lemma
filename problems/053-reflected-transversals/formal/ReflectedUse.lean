import ReflectedHit

/-! Total domination on a finite vertex set and lower bounds for indexed covers. -/
namespace Reflected
open Finset
set_option autoImplicit false
universe u v

private theorem width_of_subset {α : Type u} [DecidableEq α] {V T : Finset α} {h : ℕ}
    (sub : T ⊆ V) (large : h ≤ T.card) :
    h ≤ (V.filter fun x => x ∈ T).card :=
  large.trans (card_le_card fun _ hx => mem_filter.mpr ⟨sub hx, hx⟩)

section Graph
variable {α : Type u} (V : Finset α) (G : SimpleGraph α) [DecidableRel G.Adj]

private theorem neighbors_of_hits {S : Finset α}
    (hit : ∀ i ∈ V, ∃ x ∈ S, x ∈ V.filter (G.Adj i)) :
    ∀ i ∈ V, ∃ x ∈ S, G.Adj i x := by
  intro i hi
  obtain ⟨x, hx, adj⟩ := hit i hi
  exact ⟨x, hx, (mem_filter.mp adj).2⟩

/-- Total domination in the graph induced on V. The degree condition is vacuous on ∅. -/
theorem total_bound {d : ℕ} (hd : 4 ≤ d)
    (wide : ∀ i ∈ V, d + 1 ≤ (V.filter (G.Adj i)).card) :
    ∃ S ⊆ V, (∀ i ∈ V, ∃ x ∈ S, G.Adj i x) ∧
      ((d : ℝ) + 1) * S.card ≤ (vertex d + edge d) * V.card := by
  classical
  obtain ⟨S, sub, hit, bill⟩ :=
    transversal V V (fun i => V.filter (G.Adj i)) hd
      (fun i hi => width_of_subset (filter_subset _ _) (wide i hi))
  rw [← add_mul] at bill
  exact ⟨S, sub, neighbors_of_hits V G hit, bill⟩

theorem total_five (wide : ∀ i ∈ V, 5 ≤ (V.filter (G.Adj i)).card) :
    ∃ S ⊆ V, (∀ i ∈ V, ∃ x ∈ S, G.Adj i x) ∧ 51 * S.card ≤ 19 * V.card := by
  classical
  obtain ⟨S, sub, hit, bill⟩ :=
    five V V (fun i => V.filter (G.Adj i))
      (fun i hi => width_of_subset (filter_subset _ _) (wide i hi))
  exact ⟨S, sub, neighbors_of_hits V G hit, by omega⟩

theorem total_six (wide : ∀ i ∈ V, 6 ≤ (V.filter (G.Adj i)).card) :
    ∃ S ⊆ V, (∀ i ∈ V, ∃ x ∈ S, G.Adj i x) ∧ 11466 * S.card ≤ 3821 * V.card := by
  classical
  obtain ⟨S, sub, hit, bill⟩ :=
    six V V (fun i => V.filter (G.Adj i))
      (fun i hi => width_of_subset (filter_subset _ _) (wide i hi))
  exact ⟨S, sub, neighbors_of_hits V G hit, by omega⟩

end Graph

section Design
variable {α : Type u} {ι : Type v} (V : Finset α) (I : Finset ι) (B : ι → Finset α)

/-- Repeated blocks keep their IDs. A transversal of their complements cannot fit
inside a t-subset of V, since some block would contain that entire subset. -/
theorem cover_bound {d k t : ℕ} (hd : 4 ≤ d)
    (room : t + 1 ≤ V.card) (gap : k + (d+1) ≤ V.card)
    (size : ∀ i ∈ I, (B i).card ≤ k)
    (cover : ∀ T ⊆ V, T.card = t → ∃ i ∈ I, T ⊆ B i) :
    ((d : ℝ) + 1) * ((t : ℝ) + 1) ≤ vertex d * V.card + edge d * I.card := by
  classical
  have wide : ∀ i ∈ I, d+1 ≤ (V.filter fun x => x ∈ V \ B i).card := by
    intro i hi
    have small := size i hi
    refine width_of_subset (sdiff_subset : V \ B i ⊆ V) ?_
    exact le_trans (show d+1 ≤ V.card - (B i).card by omega) (le_card_sdiff (B i) V)
  obtain ⟨S, sub, hit, bill⟩ := transversal V I (fun i => V \ B i) hd wide
  have need : t + 1 ≤ S.card := by
    by_contra h
    obtain ⟨T, st, tv, eq⟩ := exists_subsuperset_card_eq sub
      (show S.card ≤ t by omega) (show t ≤ V.card by omega)
    obtain ⟨i, hi, contains⟩ := cover T tv eq
    obtain ⟨x, hx, outside⟩ := hit i hi
    exact (mem_sdiff.mp outside).2 (contains (st hx))
  have lower : (t : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast need
  exact (mul_le_mul_of_nonneg_left lower (add_nonneg (Nat.cast_nonneg d) zero_le_one)).trans bill

theorem cover_six {k t : ℕ} (room : t + 1 ≤ V.card) (gap : k + 6 ≤ V.card)
    (size : ∀ i ∈ I, (B i).card ≤ k)
    (cover : ∀ T ⊆ V, T.card = t → ∃ i ∈ I, T ⊆ B i) :
    11466 * (t + 1) ≤ 2292 * V.card + 1529 * I.card := by
  have bill := cover_bound V I B (by decide : 4 ≤ 5) (k := k) (t := t) room gap size cover
  rw [small.2.2.1, small.2.2.2] at bill
  norm_num at bill
  have cut : 11466 * ((t : ℝ) + 1) ≤ 2292 * V.card + 1529 * I.card := by linarith only [bill]
  exact_mod_cast cut

theorem cover60 (order : V.card = 60)
    (size : ∀ i ∈ I, (B i).card ≤ 54)
    (cover : ∀ T ⊆ V, T.card = 19 → ∃ i ∈ I, T ⊆ B i) :
    61 ≤ I.card := by
  have bill := cover_six V I B (k := 54) (t := 19) (by omega) (by omega) size cover
  omega

end Design
end Reflected
