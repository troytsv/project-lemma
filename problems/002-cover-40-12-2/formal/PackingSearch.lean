import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-! Certificate rules for a search on a finite set of candidate rows. -/
namespace CoverForty.PackingSearch
open Finset

variable {α : Type*} [DecidableEq α]

/-- A complete packing contains the chosen, uses only the live pool in addition,
and reaches the target size. The invariant is supplied by the application. -/
def Possible (good : Finset α → Prop) (chosen live : Finset α) (target : ℕ) : Prop :=
  ∃ F, good F ∧ chosen ⊆ F ∧ F ⊆ chosen ∪ live ∧ target ≤ F.card

/-- A stored permutation witness need only carry this branch to the chosen
representative. There is no assumption that a generator enumerated a group. -/
theorem orbit_split {good : Finset α → Prop} {chosen live orbit : Finset α} {pick : α} {n : ℕ}
    (transport : ∀ t ∈ orbit, ∃ e : Equiv.Perm α, e t = pick ∧
      (∀ F, good F → good (F.map e.toEmbedding)) ∧ chosen ⊆ chosen.map e.toEmbedding ∧
      (chosen ∪ live).map e.toEmbedding ⊆ chosen ∪ live)
    (possible : Possible good chosen live n) :
    Possible good chosen (live \ orbit) n ∨ Possible good (insert pick chosen) (live.erase pick) n := by
  classical
  obtain ⟨F,ok,sub,sup,sz⟩ := possible
  by_cases meets : (F ∩ orbit).Nonempty
  · obtain ⟨t,ht⟩ := meets
    obtain ⟨e,move,stable,fix,perm⟩ := transport t (mem_inter.mp ht).2
    refine Or.inr ⟨F.map e.toEmbedding,stable F ok,insert_subset ?_ (fix.trans (map_subset_map.mpr sub)),?_,by simpa⟩
    · exact mem_map.mpr ⟨t,(mem_inter.mp ht).1,move⟩
    · intro x hx
      have earlier := perm ((map_subset_map.mpr sup) hx)
      by_cases eq : x = pick
      · exact mem_union_left _ (mem_insert.mpr (Or.inl eq))
      · rcases mem_union.mp earlier with h | h
        · exact mem_union_left _ (mem_insert_of_mem h)
        · exact mem_union_right _ (mem_erase.mpr ⟨eq,h⟩)
  · refine Or.inl ⟨F,ok,sub,?_,sz⟩
    intro x hx
    rcases mem_union.mp (sup hx) with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,fun ho => meets ⟨x,mem_inter.mpr ⟨hx,ho⟩⟩⟩)

/-- Local obstructions on a chosen plus one or two rows can be checked from
any hereditary necessary condition for the whole packing. -/
theorem possible_tighten {good test : Finset α → Prop} [DecidablePred test]
    (hereditary : ∀ F, good F → ∀ Q ⊆ F, test Q)
    {chosen live : Finset α} {n : ℕ} (h : Possible good chosen live n) :
    Possible good chosen (live.filter fun t => test (insert t chosen)) n := by
  obtain ⟨F,ok,sub,sup,sz⟩ := h
  refine ⟨F,ok,sub,?_,sz⟩
  intro t ht
  rcases mem_union.mp (sup ht) with h | h
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_filter.mpr ⟨h,hereditary F ok _ (insert_subset ht sub)⟩)

theorem packing_bin_bound {good test : Finset α → Prop}
    (hereditary : ∀ F, good F → ∀ Q ⊆ F, test Q)
    {chosen live : Finset α} {n : ℕ} (h : Possible good chosen live n)
    (bins : Finset (Finset α)) (cover : live ⊆ bins.biUnion id)
    (clash : ∀ g ∈ bins, ∀ a ∈ g, ∀ b ∈ g, a ≠ b → ¬ test (insert a (insert b chosen))) :
    n ≤ chosen.card + bins.card := by
  classical
  obtain ⟨F,ok,sub,sup,sz⟩ := h
  have split : F ⊆ chosen ∪ bins.biUnion (fun g => F ∩ g) := by
    intro a ha
    rcases mem_union.mp (sup ha) with hp | hl
    · exact mem_union_left _ hp
    · obtain ⟨g,hg,ag⟩ := mem_biUnion.mp (cover hl)
      exact mem_union_right _ (mem_biUnion.mpr ⟨g,hg,mem_inter.mpr ⟨ha,ag⟩⟩)
  have one (g) (hg : g ∈ bins) : (F ∩ g).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    exact clash g hg a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 ne
      (hereditary F ok _ (insert_subset (mem_inter.mp ha).1 (insert_subset (mem_inter.mp hb).1 sub)))
  have sum := card_biUnion_le_card_mul bins (fun g => F ∩ g) 1 one
  exact sz.trans ((card_le_card split).trans ((card_union_le ..).trans (Nat.add_le_add_left (by simpa using sum) _)))

#print axioms orbit_split
#print axioms packing_bin_bound
end CoverForty.PackingSearch
