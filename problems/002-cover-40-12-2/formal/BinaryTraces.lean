import Incidence
import Mathlib.Combinatorics.SetFamily.Shatter

namespace CoverForty.Incidence
open Finset

/-- A four-bit pattern is the set of coordinates with bit one. -/
theorem two_shattered_pairs (F : Finset (Finset (Fin 4))) (hF : 7 ≤ F.card) :
    2 ≤ (F.shatterer.filter (fun s => s.card = 2)).card := by
  let pairs := F.shatterer.filter (fun s => s.card = 2)
  by_contra! small
  change pairs.card < 2 at small
  have bounded (s : Finset (Fin 4)) (hs : s ∈ F.shatterer) : s.card ≤ 2 := by
    by_contra! large
    obtain ⟨T,hTs,hT⟩ := exists_subset_card_eq (s := s) (n := 3) (by omega)
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hT
    have one (i j : Fin 4) (ne : i ≠ j) (sub : {i,j} ⊆ s) : {i,j} ∈ pairs :=
      mem_filter.mpr ⟨mem_shatterer.mpr ((mem_shatterer.mp hs).mono_right sub),by simp [ne]⟩
    have hab : {a,b} ∈ pairs := one a b ab (fun x hx => hTs (by
      simp only [mem_insert,mem_singleton] at hx ⊢
      tauto))
    have hac : {a,c} ∈ pairs := one a c ac (fun x hx => hTs (by
      simp only [mem_insert,mem_singleton] at hx ⊢
      tauto))
    have eq := card_le_one.mp (show pairs.card ≤ 1 by omega) _ hab _ hac
    have bm : b ∈ ({a,c} : Finset (Fin 4)) := eq ▸ (by simp : b ∈ ({a,b} : Finset (Fin 4)))
    simp [ab.symm,bc] at bm
  let thin := insert ∅ (univ.image (fun i : Fin 4 => ({i} : Finset (Fin 4))))
  have thinCard : thin.card ≤ 5 := by
    have h := card_insert_le (∅ : Finset (Fin 4))
      ((univ : Finset (Fin 4)).image (fun i => ({i} : Finset (Fin 4))))
    have e := card_image_le (s := (univ : Finset (Fin 4))) (f := fun i => ({i} : Finset (Fin 4)))
    simp only [card_univ,Fintype.card_fin] at e
    change thin.card ≤ _ at h
    omega
  have sub : F.shatterer ⊆ thin ∪ pairs := by
    intro s hs
    have bd := bounded s hs
    by_cases two : s.card = 2
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hs,two⟩))
    apply mem_union.mpr
    left
    rcases (show s.card = 0 ∨ s.card = 1 by omega) with zero | one
    · rw [card_eq_zero.mp zero]
      exact mem_insert_self _ _
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have count := (card_le_card sub).trans (card_union_le thin pairs)
  have p := card_le_card_shatterer F
  omega

/-- Two coordinates are shattered exactly when every choice of their two
bits is matched by a pattern in the family. -/
theorem shatters_pair_iff {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (a b : α) :
    F.Shatters {a,b} ↔ ∀ w : Finset α, ∃ r ∈ F,
      (a ∈ r ↔ a ∈ w) ∧ (b ∈ r ↔ b ∈ w) := by
  constructor
  · intro hs w
    obtain ⟨r,hr,e⟩ := hs (t := {a,b} ∩ w) inter_subset_left
    refine ⟨r,hr,?_⟩
    constructor
    · have h : a ∈ ({a,b} ∩ r : Finset α) ↔ a ∈ ({a,b} ∩ w : Finset α) := by rw [e]
      simpa using h
    · have h : b ∈ ({a,b} ∩ r : Finset α) ↔ b ∈ ({a,b} ∩ w : Finset α) := by rw [e]
      simpa using h
  · intro hs w sub
    obtain ⟨r,hr,ha,hb⟩ := hs w
    refine ⟨r,hr,?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨hpair,hir⟩ := mem_inter.mp hi
      rcases mem_insert.mp hpair with rfl | h
      · exact ha.mp hir
      · obtain rfl := mem_singleton.mp h
        exact hb.mp hir
    · intro hi
      refine mem_inter.mpr ⟨sub hi,?_⟩
      rcases mem_insert.mp (sub hi) with rfl | h
      · exact ha.mpr hi
      · obtain rfl := mem_singleton.mp h
        exact hb.mpr hi

/-- A projection omits a two-bit word exactly when the pair is not shattered. -/
theorem not_shatters_pair_iff {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (a b : α) :
    ¬ F.Shatters {a,b} ↔ ∃ w : Finset α, ∀ r ∈ F,
      ¬ ((a ∈ r ↔ a ∈ w) ∧ (b ∈ r ↔ b ∈ w)) := by
  classical
  rw [shatters_pair_iff]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := not_forall.mp h
    exact ⟨w,fun r hr hbits => hw ⟨r,hr,hbits⟩⟩
  · rintro ⟨w,hw⟩ h
    obtain ⟨r,hr,hbits⟩ := h w
    exact hw r hr hbits


/-- If each pattern meets a specified spare pattern on at least one of
its two private coordinates, the opposite two-bit word is omitted. -/
theorem not_shatters_pair_of_agree {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {a b : α} (spare : Finset α)
    (meet : ∀ r ∈ F, (a ∈ r ↔ a ∈ spare) ∨ (b ∈ r ↔ b ∈ spare)) :
    ¬ F.Shatters {a,b} := by
  classical
  intro hs
  let opposite := ({a,b} : Finset α) \ spare
  obtain ⟨r,hr,ha,hb⟩ := (shatters_pair_iff F a b).mp hs opposite
  simp only [opposite,mem_sdiff,mem_insert_self,true_and,mem_insert_of_mem (mem_singleton_self b)] at ha hb
  rcases meet r hr with h | h
  · tauto
  · tauto

#print axioms two_shattered_pairs
#print axioms not_shatters_pair_of_agree

end CoverForty.Incidence
