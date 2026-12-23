module

public import Lemma031.OriginalAffine47

@[expose] public section

open Finset
namespace Stars15.Envelope

/-- Select eight actual four-types. No weight, existence in a larger family,
    or hitting condition is imposed on the ninth row. Uniqueness is among
    completions retaining maximum degree three. -/
theorem completeEight (F : Family) (eight : F.card = 8)
    (four : ∀ p ∈ F, p.card = 4)
    (linear : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1)
    (cap : ∀ x : Site, deg F x ≤ 3) :
    let V : Edge := univ.filter fun x => deg F x = 2
    V.card = 4 ∧ V ∉ F ∧ (∀ p ∈ F, (p ∩ V).card = 1) ∧
    Rows (insert V F) ∧ (∀ x : Site, deg (insert V F) x ≤ 3) ∧
    active (insert V F) = active F ∧ (active F).card = 12 ∧
    (∀ x ∈ active F, deg (insert V F) x = 3) ∧
    (∀ U : Edge, Rows (insert U F) → (∀ x : Site, deg (insert U F) x ≤ 3) → U = V) := by
  let V : Edge := univ.filter fun x => deg F x = 2
  have two (x : Site) : x ∈ V ↔ deg F x = 2 := by simp [V]
  have hit (p : Edge) (hp : p ∈ F) : (p ∩ V).card = 1 := by
    have budget : ∑ x ∈ p, deg F x = 11 := by
      rw [← Inverse.incidences_one, ← add_sum_erase F _ hp, inter_self, four p hp]
      have once (q : Edge) (hq : q ∈ F.erase p) : (p ∩ q).card = 1 :=
        linear p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm
      rw [sum_congr rfl once, sum_const, smul_eq_mul, card_erase_of_mem hp, eight]
    have localCount (x : Site) (hx : x ∈ p) :
        deg F x + (if x ∈ V then 1 else 0) = 3 := by
      have rest := sum_le_sum (s := p.erase x) (fun y _ => cap y)
      rw [sum_const, smul_eq_mul, card_erase_of_mem hx, four p hp] at rest
      have splitSum := add_sum_erase p (deg F) hx
      rw [budget] at splitSum
      have lim := cap x
      simp only [two]
      split <;> omega
    have total := sum_congr (s₁ := p) rfl localCount
    rw [sum_add_distrib, budget, ← sum_filter, filter_mem_eq_inter,
        sum_const, smul_eq_mul, sum_const, smul_eq_mul, four p hp] at total
    omega
  have size : V.card = 4 := by
    have count := Inverse.incidences_one F V
    have once (p : Edge) (hp : p ∈ F) : (V ∩ p).card = 1 := by
      rw [inter_comm, hit p hp]
    rw [sum_congr rfl once, sum_const, smul_eq_mul, eight,
        sum_congr rfl (fun x hx => (two x).mp hx), sum_const, smul_eq_mul] at count
    omega
  have fresh : V ∉ F := by
    intro h
    have h' := hit V h
    rw [inter_self, size] at h'
    contradiction
  have rows : Rows (insert V F) := by
    refine ⟨by rw [card_insert_of_notMem fresh, eight], ?_, ?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|pf
      · exact size
      · exact four p pf
    · intro p hp q hq ne
      rcases mem_insert.mp hp with rfl|pf <;> rcases mem_insert.mp hq with rfl|qf
      · exact False.elim (ne rfl)
      · rw [inter_comm]; exact hit q qf
      · exact hit p pf
      · exact linear p pf q qf ne
  have step (U : Edge) (hu : U ∉ F) (x : Site) :
      deg (insert U F) x = deg F x + if x ∈ U then 1 else 0 := by
    have h : U ∉ star F x := fun e => hu (mem_filter.mp e).1
    by_cases hx : x ∈ U
    · change U ∉ F.filter (fun q => x ∈ q) at h
      simp only [deg, star, filter_insert, ite_eq_left hx, card_insert_of_notMem h]
    · simp [deg, star, filter_insert, hx]
  have limit (x : Site) : deg (insert V F) x ≤ 3 := by
    simp only [step V fresh, two]
    have := cap x
    split <;> omega
  have same : active (insert V F) = active F := by
    ext x
    simp only [active,mem_filter,mem_univ,true_and,step V fresh,two]
    split <;> omega
  refine ⟨size, fresh, hit, rows, limit, same, same ▸ rows.twelve limit, ?_, ?_⟩
  · intro x hx
    exact rows.three limit (same.symm ▸ hx)
  · intro U hU bound
    have unew : U ∉ F := by
      intro hu
      have eq := hU.nine
      rw [insert_eq_of_mem hu,eight] at eq
      contradiction
    apply Eq.symm
    apply eq_of_subset_of_card_le _ (by rw [size,hU.four U (mem_insert_self U F)])
    intro x hx
    have eq := (two x).mp hx
    have used : x ∈ active (insert U F) := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [step U unew,eq]
      omega
    have atCap := hU.three bound used
    rw [step U unew,eq] at atCap
    by_contra miss
    rw [ite_eq_right miss] at atCap
    contradiction

end Stars15.Envelope
