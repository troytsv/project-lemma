module

public import Lemma031.Normalize

@[expose] public section

open Finset
namespace Stars15.Envelope.Selection

/-- Adding a candidate four with weight zero tests compatibility without
    changing any original load. -/
theorem compatible {s F : Family} {w : Edge → ℝ} {k : ℝ} (h : Selection s F w k)
    {p : Edge} (four : p.card = 4) (hit : ∀ q ∈ s, (p ∩ q).Nonempty) :
    p ∈ close F := by
  by_cases ps : p ∈ s
  · exact h.recover (mem_filter.mpr ⟨ps,four⟩)
  let v (q : Edge) := if q ∈ s then w q else 0
  have same (q : Edge) (qs : q ∈ s) : v q = w q := ite_eq_left qs
  have origin : v p = 0 := ite_eq_right ps
  have incl : s ⊆ insert p s := subset_insert _ _
  have hi (a : Edge) (ha : a ∈ insert p s) (b : Edge) (hb : b ∈ insert p s) :
      (a ∩ b).Nonempty := by
    rcases mem_insert.mp ha with ap|as'
    · subst a
      rcases mem_insert.mp hb with bp|bs'
      · subst b
        rw [inter_self]
        exact card_pos.mp (by omega)
      exact hit _ bs'
    rcases mem_insert.mp hb with bp|bs'
    · subst b
      rw [inter_comm]
      exact hit _ as'
    exact h.hi _ as' _ bs'
  have hs : Selection (insert p s) F v k := by
    refine ⟨hi,?_,?_,?_,h.sub.trans incl,h.eight,h.four,h.linear,h.lim⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact origin.ge
      rw [same _ hq]
      exact h.pos _ hq
    · intro i
      have eq : load s v i = load s w i :=
        sum_congr rfl fun q hq => same q (mem_filter.mp hq).1
      rw [load,star,sum_filter,sum_insert ps,origin,ite_self,zero_add,←sum_filter]
      exact eq.le.trans (h.cap i)
    rw [sum_insert ps,origin,zero_add,sum_congr rfl same]
    exact h.dense
  exact hs.recover (mem_filter.mpr ⟨mem_insert_self _ _,four⟩)

end Stars15.Envelope.Selection
