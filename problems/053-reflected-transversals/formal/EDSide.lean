import EDLoad

namespace CriticalJoin.Greedy.EndDebit
open Finset RealPrice Restrict Restrict.Common
set_option autoImplicit false

universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
  {I : Finset ι} {F : ι → Finset α} {W U S D : Finset α} {x : ι → ℝ}

theorem inside (e : EndSide I F U S) : S ⊆ U := by
  obtain ⟨_, T, _, side, _⟩ := e
  exact fun _ ha => (mem_sdiff.mp (side.1 ha)).1

/-- The same label a is used for every touching triple. The label lies off S. -/
theorem anchor (e : EndSide I F U S) :
    ∃ a ∈ U, ∀ i ∈ active I F S, (F i ∩ U).card = 3 →
      a ∈ F i ∧ (F i ∩ S).card ≤ 1 := by
  obtain ⟨_, T, ht, side, z, hz, shape⟩ := e
  have hn : (T.erase z).Nonempty := by
    rw [Finset.card_pos.symm, card_erase_of_mem hz, ht.1]
    decide
  obtain ⟨a, ha⟩ := hn
  refine ⟨a, triple_sub ht (mem_erase.mp ha).2, ?_⟩
  intro i hi hi3
  obtain ⟨b, _, eq⟩ := (shape i hi hi3).1
  constructor
  · have haf : a ∈ F i ∩ U := by
      rw [eq]
      exact mem_insert_of_mem ha
    exact (mem_inter.mp haf).1
  · have sub : F i ∩ S ⊆ {b} := by
      intro c hc
      obtain ⟨cf,cs⟩ := mem_inter.mp hc
      obtain ⟨cu,ct⟩ := mem_sdiff.mp (side.1 cs)
      have cin : c ∈ insert b (T.erase z) := eq ▸ (mem_inter.mpr ⟨cf,cu⟩ : c ∈ F i ∩ U)
      rcases mem_insert.mp cin with rfl | ce
      · exact mem_singleton_self _
      · exact (ct (mem_erase.mp ce).2).elim
    simpa only [card_singleton] using card_le_card sub

theorem at_one (h : Traces I F W x U) (e : EndSide I F U S) (single : S.card = 1)
    (nt : ∀ i ∈ active I F S, (F i ∩ U).card ≠ 3) :
    16 ≤ ∑ i ∈ active I F S, debit F W U x i := by
  have sub := inside e
  obtain ⟨a,ha⟩ := card_eq_one.mp single
  have h1 : a ∈ S := by rw [ha]; exact mem_singleton_self _
  calc
    (16 : ℝ) = 16 * ∑ i ∈ active I F S, if a ∈ F i then x i else 0 := by
      rw [point h sub h1, mul_one]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨_,b,bs,bf⟩ := mem_active.mp hi
      rw [ha] at bs
      have ab := mem_singleton.mp bs
      subst b
      rw [ite_eq_left bf]
      exact small_debit h (active_mono sub hi) (nt i hi)

/-- Pay eight per incident unit of load. On a triple, use the load at a instead. -/
theorem at_many (h : Traces I F W x U) (e : EndSide I F U S) (many : 3 ≤ S.card) :
    16 ≤ ∑ i ∈ active I F S, debit F W U x i := by
  have sub := inside e
  obtain ⟨a, ha, tr⟩ := anchor e
  have each (i : ι) (hi : i ∈ active I F S) :
      8 * (((F i ∩ S).card : ℝ) * x i) ≤
      debit F W U x i + 8 * (if a ∈ F i then x i else 0) := by
    have act : i ∈ active I F U := active_mono sub hi
    obtain ⟨v, _, _, up⟩ := h.2.2.2.2.2 i act
    have pos := v.2.2.1.le
    by_cases h3 : (F i ∩ U).card = 3
    · obtain ⟨af,le⟩ := tr i hi h3
      have bound : ((F i ∩ S).card : ℝ) ≤ 1 := by exact_mod_cast le
      rw [ite_eq_left af]
      linarith only [nonneg h act, mul_le_mul_of_nonneg_right bound pos]
    · have inc : F i ∩ S ⊆ F i ∩ U := by
        intro c hc
        exact mem_inter.mpr ⟨(mem_inter.mp hc).1,sub (mem_inter.mp hc).2⟩
      have hs := card_le_card inc
      have bound : ((F i ∩ S).card : ℝ) ≤ 2 := by
        exact_mod_cast (show (F i ∩ S).card ≤ 2 by omega)
      have aux : (0 : ℝ) ≤ if a ∈ F i then x i else 0 := by split <;> first | exact pos | exact le_rfl
      linarith only [small_debit h act h3, aux, mul_le_mul_of_nonneg_right bound pos]
  have all := sum_le_sum each
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, side_load h sub] at all
  have h3 : (3 : ℝ) ≤ S.card := by exact_mod_cast many
  linarith only [all, point_cap h sub ha, h3]

end CriticalJoin.Greedy.EndDebit
