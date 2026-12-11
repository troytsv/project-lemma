import PentadDegree
import PentadDominance
import PentadMarkedCoverage
import PentadResidual

namespace Design16.PentadPilot

open Finset
open Design16.FourthOrder (Points)
open Design16.PentadDegree (incidence demand)

private theorem degree_split {F : Finset Points} {K : Points} (L : PhysicalLayout F K)
    (j : Fin 7) :
    incidence (fun p => L.row (markedIndex p)) j +
      incidence (fun e => L.row (unmarkedIndex e)) j = (L.column j).card := by
  let w (i : Fin 11) := if L.hole i j = true then 1 else 0
  have left (p : Fin 6) : j ∈ L.row (markedIndex p) ↔ L.hole (markedIndex p) j = true := by
    simp [PhysicalLayout.row]
  have right (e : Fin 5) : j ∈ L.row (unmarkedIndex e) ↔ L.hole (unmarkedIndex e) j = true := by
    simp [PhysicalLayout.row]
  simp only [incidence, PhysicalLayout.column, card_filter, left, right]
  exact (Fin.sum_univ_add (a := 6) (b := 5) w).symm

private theorem same_pair : ∀ p q : Fin 6, p ≠ q → p.val / 2 = q.val / 2 →
    ∃ i : Fin 3, (markedIndex p = pairRow i 0 ∧ markedIndex q = pairRow i 1) ∨
      (markedIndex p = pairRow i 1 ∧ markedIndex q = pairRow i 0) := by decide +kernel

private theorem overlap_demand {F : Finset Points} {K : Points} (L : PhysicalLayout F K)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card) (p q : Fin 6) :
    demand p q ≤ (L.row (markedIndex q) ∩ L.row (markedIndex p)).card := by
  have marked (i : Fin 6) : (markedIndex i).val < 6 := i.isLt
  by_cases eq : p = q
  · subst q
    simp [demand, L.row_size _ sz bal hk through]
  · by_cases pair : p.val / 2 = q.val / 2
    · obtain ⟨i,h | h⟩ := same_pair p q eq pair
      · rw [h.1, h.2, inter_comm]
        simpa [demand, eq, pair] using L.designated_overlap i sz bal hk through
      · rw [h.1, h.2]
        simpa [demand, eq, pair] using L.designated_overlap i sz bal hk through
    · have ne : markedIndex q ≠ markedIndex p := by
        intro e
        exact eq (Fin.ext (congrArg (fun z : Fin 11 => z.val) e.symm))
      simpa [demand, eq, pair] using
        (L.row_overlap _ _ sz bal hk through (marked q) (marked p) ne).1

/-- In a simple 3-(16,7,5) design, every five points lie in at most two blocks. -/
theorem pentad_multiplicity_le_two (F : Finset Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (K : Points) (hk : K.card = 5) : (F.filter (K ⊆ ·)).card ≤ 2 := by
  by_contra! through
  obtain ⟨L⟩ := physical_layout_exists F K sz bal hk through
  let marks := fun p => L.row (markedIndex p)
  let others := fun e => L.row (unmarkedIndex e)
  have three (i : Fin 6) : (marks i).card = 3 := by
    exact (L.row_size _ sz bal hk through).trans (ite_eq_left i.isLt)
  have two (e : Fin 5) : (others e).card = 2 := by
    apply (L.row_size _ sz bal hk through).trans
    exact ite_eq_right (by simp)
  have four (j : Fin 7) : incidence marks j + incidence others j = 4 :=
    (degree_split L j).trans (L.column_size j sz hk)
  obtain ⟨z, empty, deg, inter⟩ := PentadDegree.regular_and_exact marks others three two four
    (overlap_demand L sz bal hk through) (fun e => L.unmarked_marked_load e sz bal hk through)
  apply regular_profile_impossible marks others z _ three two deg four
  · intro e p
    apply L.no_unmarked_subrow _ _ sz bal hk through p.isLt
    simp
  · intro p q ne
    simpa [demand, ne.symm, eq_comm] using inter q p
  · intro p hp
    have pos : 0 < incidence marks z := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    omega

end Design16.PentadPilot
