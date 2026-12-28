module

public import Lemma040.EPBase

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

variable {k v : Nat} {A : Family} {w : Mask → Nat} {S : Mask}

open Pencil7 (edge test need permit tests)

/-- O contains distinct owners. E contains indices of selected exterior edges.
A repeated owner uses up another matching without increasing either count. -/
structure Plan (A : Family) (O E : Finset Nat) : Prop where
  owners : O ⊆ range 4
  picked : E ⊆ range 6
  count : O.card + E.card ≤ 3
  both : ∀ i ∈ O, ∃ j ∈ range 3, test i (2*j) ∈ A ∧ test i (2*j+1) ∈ A
  price : ∀ T ∈ A, T ∈ tests →
    (∀ e ∈ E, (T ∩ edge e).Nonempty) ∧
      ((∃ i ∈ O, lines i ⊆ T) ∨ (∃ e ∈ E, edge e ⊆ T))

private theorem cross :
    ∀ j ∈ range 3, ∀ l ∈ range 3, j ≠ l → ∀ x ∈ range 2, ∀ y ∈ range 2,
      (edge (2*j+x) ∩ edge (2*l+y)).Nonempty := by
  decide +kernel

private theorem permitted {j z : Nat} (z6 : z < 6) (s : S ∈ permit j z) :
    ∃ x ∈ range 2, edge (2*j+x) ⊆ S ∧
      ((z < 4 ∧ lines z ⊆ S) ∨ (¬z < 4 ∧ z-4=x)) := by
  by_cases lt : z < 4
  · rw [Pencil7.permit,ite_eq_left lt,Pencil7.need,ite_eq_left lt] at s
    rcases mem_insert.mp s with rfl | s
    · exact ⟨0,by decide,subset_union_right,Or.inl ⟨lt,subset_union_left⟩⟩
    · rw [mem_singleton.mp s]
      exact ⟨1,by decide,subset_union_right,Or.inl ⟨lt,subset_union_left⟩⟩
  rw [Pencil7.permit,ite_eq_right lt] at s
  obtain ⟨i,_,rfl⟩ := mem_image.mp s
  exact ⟨z-4,mem_range.mpr (by omega),subset_union_right,Or.inr ⟨lt,rfl⟩⟩

private theorem abstract_plan (f : Nat → Nat) (bounded : ∀ j ∈ range 3, f j < 6)
    (lower : ∀ j ∈ range 3, need j (f j) ⊆ A)
    (upper : ∀ T ∈ A, T ∈ tests → ∃ j ∈ range 3, T ∈ permit j (f j)) :
    ∃ O E, Plan A O E := by
  let J := (range 3).filter (fun j => f j < 4)
  let K := (range 3).filter (fun j => ¬ f j < 4)
  let X := fun j => 2*j+(f j-4)
  let O := J.image f
  let E := K.image X
  refine ⟨O,E,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (mem_filter.mp hj).2
  · intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have b := bounded j (mem_filter.mp hj).1
    have z := mem_range.mp (mem_filter.mp hj).1
    apply mem_range.mpr
    unfold X
    omega
  · have part : J.card + K.card = (range 3).card :=
      card_filter_add_card_filter_not (s := range 3) (p := fun j => f j < 4)
    rw [card_range] at part
    exact (Nat.add_le_add (show O.card ≤ J.card from card_image_le)
      (show E.card ≤ K.card from card_image_le)).trans part.le
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨jr,t⟩ := mem_filter.mp hj
    have req := lower j jr
    rw [Pencil7.need,ite_eq_left t] at req
    exact ⟨j,jr,req (mem_insert_self _ _),req (mem_insert.mpr (Or.inr (mem_singleton_self _)))⟩
  · intro T ht htest
    obtain ⟨j,hj,z⟩ := upper T ht htest
    obtain ⟨x,hx,inc,kind⟩ := permitted (bounded j hj) z
    constructor
    · intro e he
      obtain ⟨l,hl,rfl⟩ := mem_image.mp he
      obtain ⟨lr,ft⟩ := mem_filter.mp hl
      have b := bounded l lr
      have meet : (edge (2*j+x) ∩ edge (X l)).Nonempty := by
        by_cases eq : j = l
        · subst l
          have fg := (kind.resolve_left (fun h => ft h.1)).2
          unfold X
          rw [fg,inter_self]
          have small : 2*j+x ∈ range 6 := by
            have jb := mem_range.mp hj
            have xb := mem_range.mp hx
            exact mem_range.mpr (by omega)
          exact card_pos.mp (by rw [edge_card _ small]; decide)
        exact cross j hj l lr eq x hx (f l-4) (mem_range.mpr (by omega))
      obtain ⟨a,ha⟩ := meet
      exact ⟨a,mem_inter.mpr ⟨inc (mem_inter.mp ha).1,(mem_inter.mp ha).2⟩⟩
    · rcases kind with ⟨lt,all⟩ | ⟨ge,eq⟩
      · exact Or.inl ⟨f j,mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,lt⟩,rfl⟩,all⟩
      · exact Or.inr ⟨2*j+x,mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,ge⟩,by unfold X; rw [eq]⟩,inc⟩

theorem make_plan (h : Weighted k v A w) : ∃ O E, Plan A O E := by
  obtain ⟨a,ha,b,hb,c,hc,lo,up⟩ := Pencil7.choose h
  let f := fun j : Nat => if j = 0 then a else if j = 1 then b else c
  refine abstract_plan f ?_ ?_ ?_
  · intro j hj
    have l := mem_range.mp hj
    have d : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases d with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · intro j hj T ht
    apply lo
    have l := mem_range.mp hj
    have d : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases d with rfl | rfl | rfl
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ht)))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr ht)))
    · exact mem_union.mpr (Or.inr ht)
  · intro T ht testT
    rcases mem_union.mp (up T ht testT) with h01 | h2
    · rcases mem_union.mp h01 with h0 | h1
      · exact ⟨0,by decide,h0⟩
      · exact ⟨1,by decide,h1⟩
    · exact ⟨2,by decide,h2⟩

end Capacity16.Pencil8
