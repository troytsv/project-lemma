module

public import Lemma040.EightWorld

@[expose] public section

namespace Eight
open Column Finset
set_option autoImplicit false

/-- Each label through x accounts for at most seven other point IDs. -/
private theorem board_contacts (P : Capacity16.Board 27) (size : ∀ j, (P j).card = 8)
    (x : Point) (S : Finset (Fin 16)) :
    (∀ j ∈ S, x ∈ P j) →
    ∀ Y : Finset Point, (∀ y ∈ Y, y ≠ x ∧ ∃ j ∈ S, y ∈ P j) → Y.card ≤ 7 * S.card := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ Y hY
    have he : Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨j, hj, _⟩ := (hY y hy).2
      exact notMem_empty j hj
    simp [he]
  | insert j S hj ih =>
    intro hx Y hY
    let T := (P j).erase x
    have hT : T.card = 7 := by
      change ((P j).erase x).card = 7
      rw [card_erase_of_mem (hx j (mem_insert_self _ _)), size]
    have rest : (Y \ T).card ≤ 7 * S.card := by
      apply ih (fun i hi => hx i (mem_insert_of_mem hi))
      intro y hy
      obtain ⟨hyY, hyT⟩ := mem_sdiff.mp hy
      obtain ⟨hne, i, hi, hiy⟩ := hY y hyY
      refine ⟨hne, i, ?_, hiy⟩
      rcases mem_insert.mp hi with rfl | hi
      · exact False.elim (hyT (mem_erase.mpr ⟨hne, hiy⟩))
      · exact hi
    have bound : Y.card ≤ (Y \ T).card + T.card := card_le_card_sdiff_add_card
    rw [card_insert_of_notMem hj]
    omega

/-- The maximizing label may be tied, including when there are no low points. -/
private theorem board_mark (d : Fin 16 → Nat) :
    ∃ m, ∀ j, d j ≤ d m := by
  have aux (S : Finset (Fin 16)) : ∃ m, ∀ j ∈ S, d j ≤ d m := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i S _ ih =>
      obtain ⟨m, hm⟩ := ih
      rcases Nat.le_total (d i) (d m) with h | h
      · refine ⟨m, ?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact h
        · exact hm j hj
      · refine ⟨i, ?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact le_rfl
        · exact (hm j hj).trans h
  obtain ⟨m, hm⟩ := aux univ
  exact ⟨m, fun j => hm j (mem_univ _)⟩

/-- Preserve all 27 point IDs and all 16 block labels, even with repeated blocks.
Pad first, then exchange the most frequent low label with label zero. -/
theorem board_start (B : Capacity16.Board 27) (h : Capacity16.Cover 8 B) :
    ∃ a : Family, Occurs start a := by
  have U : (univ : Finset Point).card = 27 := by
    rw [← card_map Fin.valEmbedding, Fin.map_valEmbedding_univ, Nat.card_Iio]
  have pad (j : Fin 16) : ∃ T : Finset Point, B j ⊆ T ∧ T.card = 8 := by
    obtain ⟨T, sub, _, sz⟩ := exists_subsuperset_card_eq
      (subset_univ (B j)) (h.1 j) (by rw [U]; decide)
    exact ⟨T, sub, sz⟩
  obtain ⟨P, hp⟩ := Classical.axiomOfChoice pad
  have size (j : Fin 16) : (P j).card = 8 := (hp j).2
  let L (x : Point) := univ.filter (fun j => x ∈ P j)
  have degree (x : Point) : 4 ≤ (L x).card := by
    have contacts := board_contacts P size x (L x)
      (fun _ hj => (mem_filter.mp hj).2) (univ.erase x)
    have bound : (univ.erase x).card ≤ 7 * (L x).card := by
      apply contacts
      intro y hy
      have ne := (mem_erase.mp hy).1
      obtain ⟨j, hx, hy'⟩ := h.2 x y ne.symm
      exact ⟨ne, j, mem_filter.mpr ⟨mem_univ _, (hp j).1 hx⟩, (hp j).1 hy'⟩
    rw [card_erase_of_mem (mem_univ _), U] at bound
    omega
  let d (j : Fin 16) := (univ.filter (fun x : Point => (L x).card = 4 ∧ x ∈ P j)).card
  obtain ⟨m, hm⟩ := board_mark d
  let σ (j : Fin 16) := if j = 0 then m else if j = m then 0 else j
  have first : σ 0 = m := by simp [σ]
  have undo (j : Fin 16) : σ (σ j) = j := by
    by_cases hj : j = 0
    · subst j
      by_cases h0 : m = 0 <;> simp [σ, h0]
    by_cases he : j = m
    · subst j
      simp [σ, hj]
    simp [σ, hj, he]
  let name (j : Fin 16) := (σ j).val
  have encode (x : Point) : ∃ z < 2^16, cells z = (L x).image name := by
    apply represent
    intro z hz
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (σ j).isLt
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice encode
  have weight (x : Point) : count (a x) = (L x).card := by
    rw [count_card, (ha x).2]
    apply card_image_of_injective
    intro j k he
    have eq : σ j = σ k := Fin.ext he
    exact (undo j).symm.trans ((congrArg σ eq).trans (undo k))
  have bit (x : Point) (j : Fin 16) : (a x).testBit j.val = true ↔ x ∈ P (σ j) := by
    constructor
    · intro hx
      have hj : j.val ∈ cells (a x) := mem_cells.mpr ⟨j.isLt, hx⟩
      rw [(ha x).2] at hj
      obtain ⟨i, hi, he⟩ := mem_image.mp hj
      have eq : σ i = j := Fin.ext he
      rw [← eq, undo]
      exact (mem_filter.mp hi).2
    · intro hx
      have hj : j.val ∈ cells (a x) := by
        rw [(ha x).2]
        exact mem_image.mpr ⟨σ j, mem_filter.mpr ⟨mem_univ _, hx⟩, congrArg Fin.val (undo j)⟩
      exact (mem_cells.mp hj).2
  have big (x : Point) : 4 ≤ count (a x) := by
    rw [weight x]
    exact degree x
  have meet (x y : Point) : intersects (a x) (a y) := by
    apply (intersects_iff _ _).mpr
    by_cases eq : x = y
    · subst y
      have sz := big x
      rw [count_card] at sz
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (cells (a x)).card by omega)
      exact ⟨j, mem_inter.mpr ⟨hj, hj⟩⟩
    obtain ⟨j, hx, hy⟩ := h.2 x y eq
    have seen (u : Point) (hu : u ∈ B j) : name j ∈ cells (a u) := by
      rw [(ha u).2]
      exact mem_image_of_mem name (mem_filter.mpr ⟨mem_univ _, (hp j).1 hu⟩)
    exact ⟨name j, mem_inter.mpr ⟨seen x hx, seen y hy⟩⟩
  have load (j : Fin 16) : pop a j.val = 8 := by
    refine Eq.trans ?_ (size (σ j))
    unfold pop
    apply congrArg Finset.card
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact bit x j
  have lowsAt (j : Fin 16) : popLow a j.val = d (σ j) := by
    unfold popLow d
    apply congrArg Finset.card
    ext x
    rw [mem_filter, mem_filter, weight x, bit x j]
  refine ⟨⟨a, fun x => (ha x).1, big, meet, fun j hj => load ⟨j, hj⟩⟩, ?_⟩
  refine ⟨by simp [start], ?_, fun bad => False.elim (bad rfl)⟩
  change ∀ j < 16, popLow a j ≤ popLow a 0
  intro j hj
  have top := lowsAt 0
  rw [first] at top
  exact (lowsAt ⟨j, hj⟩).le.trans ((hm (σ ⟨j, hj⟩)).trans top.ge)

end Eight
