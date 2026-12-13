module

public import Path

@[expose] public section


namespace Zebra
open Finset

/-- Label 0 marks the separator. Distinct positive labels cannot be adjacent. -/
def Separates {V : Type*} (adj : V → V → Prop) (label : V → ℕ) : Prop :=
  ∀ a b, adj a b → label a = 0 ∨ label b = 0 ∨ label a = label b

/-- Along a simple path, each outside class starts at the first vertex,
after some separator vertex, or is represented by an unvisited vertex. -/
theorem separator_bound {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} {m : ℕ} {f : Fin m → V}
    (hp : IsPath adj f) (label : V → ℕ) (hs : Separates adj label) :
    m + ((univ.image label).erase 0).card ≤ Fintype.card V +
      (univ.filter (fun x => label x = 0)).card + 1 := by
  let paint (i : ℕ) := if h : i < m then label (f ⟨i,h⟩) else 0
  have paint_eq (i : Fin m) : paint i.val = label (f i) := by simp [paint]
  let slots := univ.filter (fun i : Fin m => label (f i) = 0)
  let covered := insert (paint 0) (slots.image fun i => paint (i.val+1))
  have seen (j : ℕ) (hj : j < m) (hne : paint j ≠ 0) : paint j ∈ covered := by
    induction j with
    | zero => exact mem_insert_self _ _
    | succ j ih =>
      let a : Fin m := ⟨j,by omega⟩
      let b : Fin m := ⟨j+1,hj⟩
      have ha : paint j = label (f a) := paint_eq a
      have hb : paint (j+1) = label (f b) := paint_eq b
      rcases hs _ _ (hp.2 a b rfl) with hz | hz | he
      · exact mem_insert_of_mem (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩)
      · exact (hne (hb.trans hz)).elim
      · have eq := (ha.trans he).trans hb.symm
        exact eq ▸ ih (by omega) (fun h => hne (eq.symm.trans h))
  let missed := univ \ (univ.image f)
  have all_labels : (univ.image label).erase 0 ⊆ covered ∪ missed.image label := by
    intro t ht
    obtain ⟨nz,ht'⟩ := mem_erase.mp ht
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht'
    by_cases h : v ∈ univ.image f
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_union_left _ ((paint_eq i) ▸ seen i.val i.isLt (by rwa [paint_eq]))
    · exact mem_union_right _ (mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,h⟩,rfl⟩)
  have slots_le : slots.card ≤ (univ.filter (fun x => label x = 0)).card := by
    rw [← card_image_of_injective slots hp.1]
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have cov : covered.card ≤ slots.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  have unused : missed.card + m = Fintype.card V := by
    have t := card_sdiff_add_card_eq_card (subset_univ (univ.image f))
    rw [card_image_of_injective _ hp.1,card_univ,Fintype.card_fin,card_univ] at t
    exact t
  have cnt := (card_le_card all_labels).trans (card_union_le _ _)
  have lim : (missed.image label).card ≤ missed.card := card_image_le
  omega

#print axioms separator_bound
end Zebra
