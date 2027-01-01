import ReflectedJoin

/-! Trim within the vertex set. Keep the original edge labels, even on equal traces. -/
namespace Reflected
open Finset
set_option autoImplicit false
universe u v

variable {α : Type u} {ι : Type v} [DecidableEq α] [DecidableEq ι]
    (V : Finset α) (E : Finset ι) (F : ι → Finset α)

/-- No finiteness assumption on the ambient types is needed. -/
theorem transversal {d : ℕ} (hd : 4 ≤ d)
    (wide : ∀ i ∈ E, d+1 ≤ (V.filter fun x => x ∈ F i).card) :
    ∃ S ⊆ V, (∀ i ∈ E, ∃ x ∈ S, x ∈ F i) ∧
      ((d : ℝ) + 1) * S.card ≤ vertex d * V.card + edge d * E.card := by
  have trim (i : ι) : ∃ T ⊆ V.filter (fun x => x ∈ F i), i ∈ E → T.card = d+1 := by
    by_cases hi : i ∈ E
    · obtain ⟨T, sub, size⟩ := exists_subset_card_eq (wide i hi)
      exact ⟨T, sub, fun _ => size⟩
    · exact ⟨∅, empty_subset _, fun h => (hi h).elim⟩
  choose T sub size using trim
  let G (x : α) := E.filter fun i => x ∈ T i
  have rows (i : ι) (hi : i ∈ E) : (V.filter fun x => i ∈ G x).card = d+1 := by
    have eq : V.filter (fun x => i ∈ G x) = T i := by
      ext x
      simp only [G, mem_filter, hi, true_and]
      exact ⟨And.right, fun h => ⟨(mem_filter.mp (sub i h)).1, h⟩⟩
    rw [eq, size i hi]
  obtain ⟨S, inc, hit, result⟩ := indexed V G E hd rows
  refine ⟨S, inc, ?_, result⟩
  intro i hi
  obtain ⟨x, hx, hx'⟩ := hit i hi
  exact ⟨x, hx, (mem_filter.mp (sub i (mem_filter.mp hx').2)).2⟩

theorem five (wide : ∀ i ∈ E, 5 ≤ (V.filter fun x => x ∈ F i).card) :
    ∃ S ⊆ V, (∀ i ∈ E, ∃ x ∈ S, x ∈ F i) ∧ 51 * S.card ≤ 11 * V.card + 8 * E.card := by
  obtain ⟨S, inc, hit, bound⟩ := transversal V E F (by decide : 4 ≤ 4) wide
  rw [small.1, small.2.1] at bound
  norm_num at bound
  have line : 51 * (S.card : ℝ) ≤ 11 * V.card + 8 * E.card := by linarith only [bound]
  exact ⟨S, inc, hit, by exact_mod_cast line⟩

theorem six (wide : ∀ i ∈ E, 6 ≤ (V.filter fun x => x ∈ F i).card) :
    ∃ S ⊆ V, (∀ i ∈ E, ∃ x ∈ S, x ∈ F i) ∧
      11466 * S.card ≤ 2292 * V.card + 1529 * E.card := by
  obtain ⟨S, inc, hit, bound⟩ := transversal V E F (by decide : 4 ≤ 5) wide
  rw [small.2.2.1, small.2.2.2] at bound
  norm_num at bound
  have line : 11466 * (S.card : ℝ) ≤ 2292 * V.card + 1529 * E.card := by linarith only [bound]
  exact ⟨S, inc, hit, by exact_mod_cast line⟩

end Reflected
