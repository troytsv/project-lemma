module

public import Lemma031.CompleteEight
public import Lemma031.OriginalMass47

@[expose] public section

open Finset
namespace Stars15.Envelope

/-- If a physical type meets all eight real rows and uses exactly three
    active labels, those three lines partition the nine completed rows.
    Any number of inactive labels on the type is allowed. -/
theorem tripleEight (F : Family) (eight : F.card = 8)
    (four : ∀ p ∈ F, p.card = 4)
    (linear : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1)
    (cap : ∀ x : Site, deg F x ≤ 3)
    (P : Edge) (size : (active F ∩ P).card = 3)
    (hit : ∀ p ∈ F, (P ∩ p).Nonempty) :
    let V : Edge := univ.filter fun x => deg F x = 2
    ∀ p ∈ insert V F, ((active F ∩ P) ∩ p).card = 1 := by
  let V : Edge := univ.filter fun x => deg F x = 2
  let B := active F ∩ P
  change B.card = 3 at size
  obtain ⟨_,fresh,once,rows,_,_,_,regular,_⟩ := completeEight F eight four linear cap
  let G := insert V F
  change Rows G at rows
  change ∀ x ∈ active F, deg G x = 3 at regular
  have total : ∑ p ∈ G, (B ∩ p).card = 9 := by
    rw [Inverse.incidences_one, sum_congr rfl
      (fun x hx => regular x (mem_inter.mp hx).1), sum_const, smul_eq_mul, size]
  have splitSum : (B ∩ V).card + ∑ p ∈ F, (B ∩ p).card = 9 := by
    rw [← total, show G = insert V F from rfl, sum_insert fresh]
  have lo (p : Edge) (hp : p ∈ F) : 1 ≤ (B ∩ p).card :=
    card_pos.mpr (trim_hits hit p hp)
  have realRows (p : Edge) (hp : p ∈ F) : (B ∩ p).card = 1 := by
    -- Seven other rows each need a hit, so this row takes at most two.
    have rest := sum_le_sum (s := F.erase p) (fun q hq => lo q (mem_erase.mp hq).2)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hp, eight] at rest
    have splitRow := add_sum_erase F (fun q => (B ∩ q).card) hp
    have upper : (B ∩ p).card ≤ 2 := by omega
    -- Choose a label of p outside B and the virtual row.
    have gap : ¬ p ⊆ (B ∩ p) ∪ (p ∩ V) := by
      intro sub
      have bound := (card_le_card sub).trans (card_union_le _ _)
      rw [four p hp, once p hp] at bound
      omega
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr gap
    obtain ⟨xp,out⟩ := mem_sdiff.mp hx
    have xb : x ∉ B := fun h => out (mem_union_left _ (mem_inter.mpr ⟨h,xp⟩))
    have xv : x ∉ V := fun h => out (mem_union_right _ (mem_inter.mpr ⟨xp,h⟩))
    have xa : x ∈ active F := mem_filter.mpr ⟨mem_univ _,
      card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,xp⟩⟩⟩
    -- All three rows through x are real. Each of the three chosen labels
    -- occurs in at most one such row, so every row here gets just one.
    have lower (q : Edge) (hq : q ∈ star G x) : 1 ≤ (B ∩ q).card := by
      obtain ⟨qg,xq⟩ := mem_filter.mp hq
      exact lo q ((mem_insert.mp qg).resolve_left (fun eq => xv (eq ▸ xq)))
    have bound := sum_le_sum (s := B)
      (fun y hy => rows.pair_le (show y ≠ x from fun e => xb (e ▸ hy)))
    rw [sum_const, smul_eq_mul, size, ← star_incidence] at bound
    have n : (star G x).card = 3 := regular x xa
    have exactHits := (sum_eq_sum_iff_of_le lower).mp
      (le_antisymm (sum_le_sum lower) (by rw [sum_const,smul_eq_mul,n]; exact bound))
    exact (exactHits p (mem_filter.mpr ⟨mem_insert_of_mem hp,xp⟩)).symm
  change ∀ p ∈ insert V F, (B ∩ p).card = 1
  intro p hp
  rcases mem_insert.mp hp with eq|pf
  · change p = V at eq
    rw [sum_congr rfl realRows, sum_const, smul_eq_mul, eight] at splitSum
    rw [eq]
    omega
  · exact realRows p pf

end Stars15.Envelope
