import PencilSpare
import PencilPhysical

namespace CoverForty.PencilSpare

open Finset Incidence PencilRows

theorem exterior_petal_cap {B : Blocks} (full : ∀ i, (B i).card = 12)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) {x : Point}
    (hx : x ∈ centers B slots) (i : Fin 4) (v : Fin 3)
    (hv : petal i v ∈ row B x) : (B (petal i v) ∩ exterior B).card ≤ 9 := by
  let T : Finset Point := {x, slots (i,false), slots (i,true)}
  have hf : slots (i,false) ≠ slots (i,true) := fun h =>
    Bool.false_ne_true (congrArg Prod.snd (slots.injective h))
  have hn (w : Bool) : x ≠ slots (i,w) := by
    intro eq
    exact (mem_sdiff.mp hx).2 (mem_map.mpr ⟨(i,w), mem_univ _, eq.symm⟩)
  have ht : T.card = 3 := by simp [T, hf, hn]
  have hsub : T ⊆ B (petal i v) := by
    intro z hz
    have hit (w : Bool) : slots (i,w) ∈ B (petal i v) := by
      apply (mem_filter.mp (show petal i v ∈ row B (slots (i,w)) from ?_)).2
      rw [r, ray]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
    simp only [T, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_filter.mp hv).2
    · exact hit false
    · exact hit true
  have hinside : T ⊆ B 0 := by
    have hcopy (w : Bool) : slots (i,w) ∈ B 0 :=
      copies_in_center r (mem_map.mpr ⟨(i,w), mem_univ _, rfl⟩)
    intro z hz
    simp only [T, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_sdiff.mp hx).1
    · exact hcopy false
    · exact hcopy true
  have hdis : Disjoint T (B (petal i v) ∩ exterior B) := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact (mem_sdiff.mp (mem_inter.mp hz').2).2 (hinside hz)
  have hl : (T ∪ (B (petal i v) ∩ exterior B)).card ≤ (B (petal i v)).card :=
    card_le_card (union_subset hsub inter_subset_left)
  rw [card_union_of_disjoint hdis, ht, full] at hl
  omega

theorem physical_exterior_cover {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots)
    {x : Point} (hx : x ∈ centers B slots) (j k : Fin 4) (a b : Fin 3) (s : Block)
    (hrow : row B x = {0, petal j a, petal k b, s}) :
    ExteriorCover (exterior B) (B (petal j a) ∩ exterior B)
      (B (petal k b) ∩ exterior B) (B s ∩ exterior B) := by
  refine ⟨inter_subset_right, inter_subset_right, exterior_petal_cap full r hx j a ?_, exterior_petal_cap full r hx k b ?_, ?_⟩
  · rw [hrow]; simp
  · rw [hrow]; simp
  · intro y hy
    obtain ⟨i, hi⟩ := card_pos.mp (positive_hits cov x y)
    obtain ⟨hi₁, hi₂⟩ := mem_inter.mp hi
    rw [hrow] at hi₁
    have hyi := (mem_filter.mp hi₂).2
    simp only [mem_insert, mem_singleton] at hi₁
    rcases hi₁ with rfl | rfl | rfl | rfl
    · exact ((mem_sdiff.mp hy).2 hyi).elim
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hyi,hy⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hyi,hy⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hyi,hy⟩)


private theorem block_partition (i : Block) :
    i = 0 ∨ i ∈ petalBlocks ∨ i = 13 ∨ i = 14 := by
  fin_cases i <;> decide

structure CenterEndpoints (B : Blocks) (slots : Fin 4 × Bool ↪ Point) where
  left : Point → Fin 4 × Fin 3
  right : Point → Fin 4 × Fin 3
  leftMem : ∀ x ∈ centers B slots, petal (left x).1 (left x).2 ∈ row B x
  rightMem : ∀ x ∈ centers B slots, petal (right x).1 (right x).2 ∈ row B x
  distinct : ∀ x ∈ centers B slots, left x ≠ right x
  rowSubset : ∀ x ∈ centers B slots, row B x ⊆
    {0, petal (left x).1 (left x).2, petal (right x).1 (right x).2, 13, 14}

def CenterEndpoints.leftExterior {B : Blocks} {slots : Fin 4 × Bool ↪ Point}
    (E : CenterEndpoints B slots) (x : Point) : Finset Point :=
  B (petal (E.left x).1 (E.left x).2) ∩ exterior B

def CenterEndpoints.rightExterior {B : Blocks} {slots : Fin 4 × Bool ↪ Point}
    (E : CenterEndpoints B slots) (x : Point) : Finset Point :=
  B (petal (E.right x).1 (E.right x).2) ∩ exterior B

noncomputable def centerEndpoints {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) :
    CenterEndpoints B slots := by
  classical
  have hp (x : Point) : ∃ l q : Fin 4 × Fin 3, x ∈ centers B slots →
      petal l.1 l.2 ≠ petal q.1 q.2 ∧
      row B x ∩ petalBlocks = {petal l.1 l.2, petal q.1 q.2} := by
    by_cases hx : x ∈ centers B slots
    · obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (center_petals full cov r hx)
      have ip := (mem_inter.mp (show i ∈ row B x ∩ petalBlocks by rw [eq]; simp)).2
      have jp := (mem_inter.mp (show j ∈ row B x ∩ petalBlocks by rw [eq]; simp)).2
      obtain ⟨l,_,rfl⟩ := mem_image.mp ip
      obtain ⟨q,_,rfl⟩ := mem_image.mp jp
      exact ⟨l,q,fun _ => ⟨ne,eq⟩⟩
    · exact ⟨(0,0),(0,0),fun hc => (hx hc).elim⟩
  choose l q hp using hp
  refine ⟨l,q,?_,?_,?_,?_⟩
  · intro x hx
    exact (mem_inter.mp (show petal (l x).1 (l x).2 ∈ row B x ∩ petalBlocks by
      rw [(hp x hx).2]; simp)).1
  · intro x hx
    exact (mem_inter.mp (show petal (q x).1 (q x).2 ∈ row B x ∩ petalBlocks by
      rw [(hp x hx).2]; simp)).1
  · intro x hx he
    exact (hp x hx).1 (by rw [he])
  · intro x hx i hi
    rcases block_partition i with h | h | h | h
    · simp [h]
    · have hm := mem_inter.mpr ⟨hi,h⟩
      rw [(hp x hx).2] at hm
      simp only [mem_insert, mem_singleton] at hm ⊢
      rcases hm with h' | h' <;> simp [h']
    · simp [h]
    · simp [h]


theorem CenterEndpoints.exterior_caps {B : Blocks} {slots : Fin 4 × Bool ↪ Point}
    (E : CenterEndpoints B slots) (full : ∀ i, (B i).card = 12) (r : Rays B slots)
    {x : Point} (hx : x ∈ centers B slots) :
    (E.leftExterior x).card ≤ 9 ∧ (E.rightExterior x).card ≤ 9 :=
  ⟨exterior_petal_cap full r hx _ _ (E.leftMem x hx),
    exterior_petal_cap full r hx _ _ (E.rightMem x hx)⟩

theorem CenterEndpoints.covers_exterior {B : Blocks} {slots : Fin 4 × Bool ↪ Point}
    (E : CenterEndpoints B slots) (cov : L14.CoversPairs B)
    {x : Point} (hx : x ∈ centers B slots) {y : Point} (hy : y ∈ exterior B) :
    y ∈ E.leftExterior x ∨ y ∈ E.rightExterior x ∨
      (x ∈ B 13 ∧ y ∈ B 13) ∨ (x ∈ B 14 ∧ y ∈ B 14) := by
  obtain ⟨i,hi⟩ := card_pos.mp (positive_hits cov x y)
  obtain ⟨xi,yi⟩ := mem_inter.mp hi
  have options := E.rowSubset x hx xi
  simp only [mem_insert,mem_singleton] at options
  rcases options with rfl | rfl | rfl | rfl | rfl
  · exact ((mem_sdiff.mp hy).2 (mem_filter.mp yi).2).elim
  · exact Or.inl (mem_inter.mpr ⟨(mem_filter.mp yi).2,hy⟩)
  · exact Or.inr (Or.inl (mem_inter.mpr ⟨(mem_filter.mp yi).2,hy⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨(mem_filter.mp xi).2,(mem_filter.mp yi).2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(mem_filter.mp xi).2,(mem_filter.mp yi).2⟩))

theorem CenterEndpoints.mem_spares {B : Blocks} {slots : Fin 4 × Bool ↪ Point}
    (E : CenterEndpoints B slots) (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) : centers B slots ⊆ B 13 ∪ B 14 := by
  intro x hm
  by_contra hn
  have hsmall : row B x ⊆ {0, petal (E.left x).1 (E.left x).2,
      petal (E.right x).1 (E.right x).2} := by
    intro i hi
    have h := E.rowSubset x hm hi
    simp only [mem_insert, mem_singleton] at h ⊢
    rcases h with h | h | h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hn (mem_union_left _ (mem_filter.mp hi).2)).elim
    · exact (hn (mem_union_right _ (mem_filter.mp hi).2)).elim
  have hle := card_le_card hsmall
  have h₁ := card_insert_le (0 : Block) ({petal (E.left x).1 (E.left x).2, petal (E.right x).1 (E.right x).2} : Finset Block)
  have h₂ := card_insert_le (petal (E.left x).1 (E.left x).2) ({petal (E.right x).1 (E.right x).2} : Finset Block)
  rw [card_singleton] at h₂
  have hmin := min_rank (B := B) (fun i => (full i).le) cov x
  change 4 ≤ (row B x).card at hmin
  omega

theorem physical_spare_dichotomy {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots)
    (E : CenterEndpoints B slots) :
    centers B slots ⊆ B 13 ∩ B 14 ∨
      SplitSpare (centers B slots) (exterior B) (B 13) (B 14)
        E.leftExterior E.rightExterior := by
  obtain ⟨hx,hc⟩ := sizes full r
  have hsep : Disjoint (centers B slots) (exterior B) := by
    exact disjoint_left.mpr fun _ ha hd => (mem_sdiff.mp hd).2 (mem_sdiff.mp ha).1
  have row_eq (x : Point) (hm : x ∈ centers B slots) (s t : Block)
      (hs : x ∈ B s) (ht : x ∉ B t)
      (hst : (s = 13 ∧ t = 14) ∨ (s = 14 ∧ t = 13)) :
      row B x = {0, petal (E.left x).1 (E.left x).2,
        petal (E.right x).1 (E.right x).2, s} := by
    have zeroMem : (0 : Block) ∈ row B x := mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hm).1⟩
    have spareMem : s ∈ row B x := mem_filter.mpr ⟨mem_univ _,hs⟩
    apply Subset.antisymm
    · intro i hi
      have h := E.rowSubset x hm hi
      simp only [mem_insert,mem_singleton] at h ⊢
      rcases h with h | h | h | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases hst with ⟨rfl,_⟩ | ⟨_,rfl⟩
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact (ht (mem_filter.mp hi).2).elim
      · rcases hst with ⟨_,rfl⟩ | ⟨rfl,_⟩
        · exact (ht (mem_filter.mp hi).2).elim
        · exact Or.inr (Or.inr (Or.inr rfl))
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact zeroMem
      · exact E.leftMem x hm
      · exact E.rightMem x hm
      · exact spareMem
  refine spare_dichotomy hc hx hsep (full 13).le (full 14).le (E.mem_spares full cov) ?_ ?_
  · intro x hm ha hd
    exact physical_exterior_cover full cov r hm _ _ _ _ _ (row_eq x hm 13 14 ha hd (Or.inl ⟨rfl,rfl⟩))
  · intro x hm hd ha
    exact physical_exterior_cover full cov r hm _ _ _ _ _ (row_eq x hm 14 13 hd ha (Or.inr ⟨rfl,rfl⟩))

end CoverForty.PencilSpare
