module

public import Lemma040.C16Fours

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false

private theorem occupied {U : Finset (Finset Nat)} {w : Finset Nat → Nat} {m : Nat}
    (mp : 0 < m) (p : m ≤ 2 * (∑ x ∈ U, w x)) : U.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty, Nat.mul_zero] at p
  exact (Nat.not_le.mpr mp) p

/- Two whole lines and one additional type cannot all use one tag. -/
private theorem tag_overflow {T U V : Finset (Finset Nat)} {w : Finset Nat → Nat}
    {t : Finset Nat → Finset Nat} {m : Nat} {x : Finset Nat}
    (pos : ∀ y ∈ T, 0 < w y)
    (tm : ∀ y ∈ T, (∑ z ∈ T.filter (fun z => t z = t y), w z) ≤ m)
    (u : U ⊆ T) (v : V ⊆ T) (uv : Disjoint U V)
    (p : m ≤ 2 * (∑ y ∈ U, w y)) (q : m ≤ 2 * (∑ y ∈ V, w y))
    (hx : x ∈ T) (xu : x ∉ U) (xv : x ∉ V)
    (tu : ∀ y ∈ U, t y = t x) (tv : ∀ y ∈ V, t y = t x) : False := by
  have outside : x ∉ U ∪ V := fun h => (mem_union.mp h).elim xu xv
  have sub : insert x (U ∪ V) ⊆ T.filter (fun y => t y = t x) := by
    intro y hy
    apply mem_filter.mpr
    rcases mem_insert.mp hy with h | h
    · subst y
      exact ⟨hx, rfl⟩
    rcases mem_union.mp h with a | a
    · exact ⟨u a, tu y a⟩
    · exact ⟨v a, tv y a⟩
  have le : (∑ y ∈ insert x (U ∪ V), w y) ≤ m := by
    exact le_trans (sum_le_sum_of_subset sub) (tm x hx)
  rw [sum_insert outside, sum_union uv] at le
  have wx := pos x hx
  omega

private theorem forced_tag {a b d r s z : Finset Nat} (ne : a ≠ b) (eq : r = s)
    (h : a = d ∨ r = z) (k : b = d ∨ s = z) : z = r := by
  rcases h with ha | hr
  · have hs := k.resolve_left (fun hb => ne (ha.trans hb.symm))
    exact (eq.trans hs).symm
  · exact hr.symm

/- A differing pair forces the third line to use its tag. Any choice on
   that line then forces one more entire line, which exceeds the budget. -/
private theorem centres_agree {T U V W : Finset (Finset Nat)} {w : Finset Nat → Nat}
    {c t : Finset Nat → Finset Nat} {m : Nat}
    (mp : 0 < m) (pos : ∀ x ∈ T, 0 < w x) (u : U ⊆ T) (v : V ⊆ T) (b : W ⊆ T)
    (uv : Disjoint U V) (ub : Disjoint U W) (vb : Disjoint V W)
    (cu : ∀ x ∈ U, ∀ y ∈ V, c x = c y ∨ t x = t y)
    (cv : ∀ x ∈ U, ∀ y ∈ W, c x = c y ∨ t x = t y)
    (cw : ∀ x ∈ V, ∀ y ∈ W, c x = c y ∨ t x = t y)
    (tm : ∀ x ∈ T, (∑ y ∈ T.filter (fun y => t y = t x), w y) ≤ m)
    (p : m ≤ 2 * (∑ x ∈ U, w x)) (q : m ≤ 2 * (∑ x ∈ V, w x))
    (r : m ≤ 2 * (∑ x ∈ W, w x)) : ∀ x ∈ U, ∀ y ∈ V, c x = c y := by
  intro x hx y hy
  by_contra ne
  have eq := (cu x hx y hy).resolve_left ne
  have tw : ∀ z ∈ W, t z = t x :=
    fun z hz => forced_tag ne eq (cv x hx z hz) (cw y hy z hz)
  obtain ⟨z, hz⟩ := occupied mp r
  by_cases ex : c x = c z
  · have ey : c y ≠ c z := fun h => ne (ex.trans h.symm)
    refine tag_overflow pos tm u b ub p r (v hy)
      (fun h => disjoint_left.mp uv h hy) (disjoint_left.mp vb hy)
      ?_ (fun a ha => (tw a ha).trans eq)
    intro a ha
    exact forced_tag ey (eq.symm.trans (tw z hz).symm)
      ((cu a ha y hy).imp Eq.symm Eq.symm) ((cv a ha z hz).imp Eq.symm Eq.symm)
  · refine tag_overflow pos tm v b vb q r (u hx)
      (disjoint_left.mp uv hx) (disjoint_left.mp ub hx) ?_ tw
    intro a ha
    exact forced_tag ex (tw z hz).symm (cu x hx a ha)
      ((cw a ha z hz).imp Eq.symm Eq.symm)

/-- Three disjoint parallel lines cannot each carry at least half the tag capacity. -/
theorem parallel {T U V W : Finset (Finset Nat)} {w : Finset Nat → Nat}
    {c t : Finset Nat → Finset Nat} {m : Nat}
    (mp : 0 < m) (pos : ∀ x ∈ T, 0 < w x) (u : U ⊆ T) (v : V ⊆ T) (b : W ⊆ T)
    (uv : Disjoint U V) (ub : Disjoint U W) (vb : Disjoint V W)
    (cu : ∀ x ∈ U, ∀ y ∈ V, c x = c y ∨ t x = t y)
    (cv : ∀ x ∈ U, ∀ y ∈ W, c x = c y ∨ t x = t y)
    (cw : ∀ x ∈ V, ∀ y ∈ W, c x = c y ∨ t x = t y)
    (cm : ∀ x ∈ T, 2 * (∑ y ∈ T.filter (fun y => c y = c x), w y) < 3*m)
    (tm : ∀ x ∈ T, (∑ y ∈ T.filter (fun y => t y = t x), w y) ≤ m)
    (p : m ≤ 2 * (∑ x ∈ U, w x)) (q : m ≤ 2 * (∑ x ∈ V, w x))
    (r : m ≤ 2 * (∑ x ∈ W, w x)) : False := by
  have a := centres_agree mp pos u v b uv ub vb cu cv cw tm p q r
  have d := centres_agree mp pos u b v ub uv vb.symm cv cu
    (fun z hz y hy => (cw y hy z hz).imp Eq.symm Eq.symm) tm p r q
  obtain ⟨x, hx⟩ := occupied mp p
  obtain ⟨y, hy⟩ := occupied mp q
  have sub : (U ∪ V) ∪ W ⊆ T.filter (fun z => c z = c x) := by
    intro z hz
    apply mem_filter.mpr
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with e | e
      · exact ⟨u e, (a z e y hy).trans (a x hx y hy).symm⟩
      · exact ⟨v e, (a x hx z e).symm⟩
    · exact ⟨b h, (d x hx z h).symm⟩
  have sep : Disjoint (U ∪ V) W := by
    apply disjoint_left.mpr
    intro z hz hw
    rcases mem_union.mp hz with h | h
    · exact disjoint_left.mp ub h hw
    · exact disjoint_left.mp vb h hw
  have le : (∑ z ∈ (U ∪ V) ∪ W, w z) ≤ ∑ z ∈ T.filter (fun z => c z = c x), w z :=
    sum_le_sum_of_subset sub
  rw [sum_union sep, sum_union uv] at le
  have bound := cm x (u hx)
  omega

end Capacity16.Grid
