import IdealDerived

namespace Design16.CycleBridge

open Finset

theorem nextBlock {A B C : Finset (Fin 15)}
    (hA : A.card = 6) (hB : B.card = 6) (hC : C.card = 6)
    (hAB : Disjoint A B) (hBC : Disjoint B C)
    (hAC : (A ∩ C).card = 0 ∨ (A ∩ C).card = 2 ∨ (A ∩ C).card = 3) :
    C = (univ \ (A ∪ B)) ∪ (A ∩ C) ∧ (A ∩ C).card = 3 := by
  have houtside : (univ \ (A ∪ B)).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hAB, hA, hB]
    decide
  have hsub : C \ A ⊆ univ \ (A ∪ B) := by
    intro x hx
    obtain ⟨hc, ha⟩ := mem_sdiff.mp hx
    have hb : x ∉ B := fun hxB => disjoint_left.mp hBC hxB hc
    simp [ha, hb]
  have hle := card_le_card hsub
  have hsplit := card_sdiff_add_card_inter C A
  rw [inter_comm C A, hC] at hsplit
  have hthree : (A ∩ C).card = 3 := by omega
  have heq : C \ A = univ \ (A ∪ B) := by
    apply eq_of_subset_of_card_le hsub
    omega
  refine ⟨?_, hthree⟩
  rw [← heq, inter_comm A C, sdiff_union_inter]

private theorem threeBlockCap {E : Finset (Finset (Fin 15))}
    (ht : ∀ T : Finset (Fin 15), T.card = 3 →
      (E.filter (fun D => T ⊆ D)).card = 1 ∨ (E.filter (fun D => T ⊆ D)).card = 2)
    {A B C : Finset (Fin 15)} (hA : A ∈ E) (hB : B ∈ E) (hC : C ∈ E)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    (A ∩ B ∩ C).card ≤ 2 := by
  by_contra! contra
  obtain ⟨T,hsub,hcard⟩ := exists_subset_card_eq (s := A ∩ B ∩ C) (n := 3) (by omega)
  have incl : ({A,B,C} : Finset (Finset (Fin 15))) ⊆ E.filter (fun D => T ⊆ D) := by
    intro D hD
    simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hA, hsub.trans (inter_subset_left.trans inter_subset_left)⟩
    · exact mem_filter.mpr ⟨hB, hsub.trans (inter_subset_left.trans inter_subset_right)⟩
    · exact mem_filter.mpr ⟨hC, hsub.trans inter_subset_right⟩
  have hle :=  card_le_card incl
  have size : ({A,B,C} : Finset (Finset (Fin 15))).card = 3 := by
    simp [card_insert_of_notMem, hAB, hAC, hBC]
  rw [size] at hle
  rcases ht T hcard with h | h <;> omega

theorem physical_cycle_bridge (E : Finset (Finset (Fin 15)))
    (hk : ∀ D ∈ E, D.card = 6)
    (hp : ∀ P : Finset (Fin 15), P.card = 2 →
      (E.filter (fun D => P ⊆ D)).card = 5)
    (ht : ∀ T : Finset (Fin 15), T.card = 3 →
      (E.filter (fun D => T ⊆ D)).card = 1 ∨ (E.filter (fun D => T ⊆ D)).card = 2) :
    (∀ A ∈ E, ∀ B ∈ E, ∀ C ∈ E, Disjoint A B → Disjoint B C → C ≠ A →
      C = (univ \ (A ∪ B)) ∪ (A ∩ C) ∧ (A ∩ C).card = 3) ∧
    (∀ A ∈ E, ∀ B ∈ E, B ≠ A → ¬ Disjoint A B →
      (A ∩ B).card = 2 ∨ (A ∩ B).card = 3) ∧
    (∀ A ∈ E, ∀ B ∈ E, ∀ C ∈ E, A ≠ B → A ≠ C → B ≠ C →
      (A ∩ B ∩ C).card ≤ 2) := by
  have h := IdealDerived.physical_ideal_intersections E hk hp ht
  refine ⟨?_, ?_, ?_⟩
  · intro A hA B hB C hC hab hbc hne
    exact nextBlock (hk A hA) (hk B hB) (hk C hC) hab hbc ((h A hA).1 C hC hne)
  · intro A hA B hB hne hn
    rcases (h A hA).1 B hB hne with hz | htwo | hthree
    · exact False.elim (hn (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)))
    · exact Or.inl htwo
    · exact Or.inr hthree
  · intro A hA B hB C hC hab hac hbc
    exact threeBlockCap ht hA hB hC hab hac hbc

end Design16.CycleBridge


