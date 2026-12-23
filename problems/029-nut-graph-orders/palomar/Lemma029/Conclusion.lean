module

public import Lemma029.Problem006
public import Lemma029.Corollaries
public import Lemma029.QuadCase
public import Lemma029.Bundle619
public import Lemma029.Target
public import Lemma029.Matched
public import Lemma029.Boundary

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


open Nut19

/-- Literal transcription of Rozman and Šparl, Table 5. -/
def table5 : List ℕ := [2839, 4313, 5377, 6103, 9101, 9557, 11153, 11761, 12631, 16711, 23237, 24289, 25483, 27319, 28339, 30379, 34459, 37519, 38413, 42617, 45581, 45679, 53821, 57103, 58939, 59953, 59959, 60163, 62203, 62809, 64963, 66691, 69521, 69689, 71977, 72257, 77299, 79741, 79993, 81377, 81493, 84001, 86683, 92263, 94901, 98029, 105181, 108733, 110333, 112183, 114181, 114223, 114817, 116059, 119467, 120751, 127891, 129091, 129931, 133249, 137281, 137789, 139651, 140513, 143119, 145217]
def here51 : List ℕ := [2839, 6103, 12631, 16711, 24289, 25483, 27319, 28339, 30379, 34459, 37519, 38413, 45679, 53821, 57103, 58939, 59953, 59959, 60163, 62203, 62809, 64963, 66691, 69689, 71977, 77299, 79741, 79993, 81493, 84001, 86683, 92263, 94901, 98029, 105181, 108733, 112183, 114181, 114223, 116059, 119467, 120751, 127891, 129091, 129931, 133249, 137281, 137789, 139651, 140513, 143119]
def outside29 : List ℕ := [2839, 6103, 12631, 16711, 27319, 28339, 30379, 34459, 37519, 45679, 57103, 58939, 59953, 59959, 60163, 62203, 66691, 77299, 79741, 86683, 94901, 112183, 116059, 119467, 120751, 127891, 129091, 129931, 143119]

theorem packProduct (d h : ℕ) : pack d h = ∏ j ∈ range h, (d+j+1) := by
  induction h with
  | zero => simp [pack]
  | succ h ih => rw [pack,prod_range_succ,ih]

theorem cycles : ∀ c ∈ ([107, 227, 359, 389, 479, 983, 1499, 6599] : List ℕ), ∀ n : ℕ, 3 ≤ n → Odd n →
    ExistsNutOfOrder (c*n) := by
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Diag.cycle107
  · exact Diag.cycle227
  · exact Diag.cycle359
  · exact Diag.cycle389
  · exact Diag.cycle479
  · exact Diag.cycle983
  · exact Diag.cycle1499
  · exact Diag.cycle6599

set_option maxHeartbeats 2500000 in
theorem census : table5.Nodup ∧ table5.length = 66 ∧
    Nut19.publishedOrders.length = 15 ∧ here51.length = 51 ∧
    Diag.additions.length = 22 ∧ outside29.length = 29 ∧
    table5.filter (fun n => decide (n ∈ Nut19.publishedOrders)) = Nut19.publishedOrders ∧
    table5.filter (fun n => decide (n ∉ Nut19.publishedOrders)) = here51 ∧
    here51.filter (fun n => decide (n ∈ Diag.additions)) = Diag.additions ∧
    here51.filter (fun n => decide (n ∉ Diag.additions)) = outside29 ∧
    outside29.filter (fun n => decide (n ≠ 86683 ∧ n ≠ 119467)) = orders := by
  decide +kernel

theorem different29 : ∀ n ∈ outside29, Beyond n := by
  intro n hn
  by_cases a : n=86683
  · exact a.symm ▸ Quad.beyond86683.beyond
  by_cases b : n=119467
  · exact b.symm ▸ Bundle.beyond119467
  have e := census.2.2.2.2.2.2.2.2.2.2
  apply Outside.beyond
  apply tableOutside
  rw [← e]
  exact List.mem_filter.mpr ⟨hn,decide_eq_true ⟨a,b⟩⟩

theorem newOrders : ∀ n ∈ here51, ExistsNutOfOrder n := by
  intro n hn
  by_cases a : n ∈ Diag.additions
  · exact Diag.diagonal n a
  apply Beyond.valid
  apply different29
  rw [← census.2.2.2.2.2.2.2.2.2.1]
  exact List.mem_filter.mpr ⟨hn,decide_eq_true a⟩

theorem entireTable : ∀ n ∈ table5, ExistsNutOfOrder n := by
  intro n hn
  by_cases a : n ∈ Nut19.publishedOrders
  · exact listed_orders n a
  apply newOrders
  rw [← census.2.2.2.2.2.2.2.1]
  exact List.mem_filter.mpr ⟨hn,decide_eq_true a⟩

end NutInc
