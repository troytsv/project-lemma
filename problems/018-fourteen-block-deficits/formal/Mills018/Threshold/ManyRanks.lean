module

public import Mills018.Threshold.Base

@[expose] public section
open Finset L14

namespace Mills018.Threshold.Near

variable (z : Near)

private theorem one_high_impossible (q : Edge) (hg : z.G = {q}) : False := by
  have hq : q ∈ z.G := by simp [hg]
  have hm : z.H = z.w q := by simp [H, hg]
  have he : z.E = ((q.card : ℝ) - 4) * z.w q := by simp [z.excessHigh, hg]
  have hf : z.F.card ≤ 13 := by
    have h := z.card_parts
    simp [hg] at h
    grind [z.hs]
  have hf' : (z.F.card : ℝ) ≤ 13 := by exact_mod_cast hf
  have hd : z.D = 1504 * (z.F.card : ℝ) - 20688 + z.w q := by simp [D, hm]
  have hw : 2356 ≤ z.w q := by linarith [z.deficit_min]
  have hpos := (z.hw q (z.highSubset hq)).le
  have hRank : q.card ≤ 6 := by
    by_contra! bad
    have hr : (7 : ℝ) ≤ q.card := by exact_mod_cast bad
    nlinarith [z.excess_le, mul_nonneg (sub_nonneg.mpr hr) hpos]
  have hb : z.w q ≤ 2724 := by
    have hmin := (z.mem_G.mp hq).2
    rcases (show q.card = 5 ∨ q.card = 6 by omega) with h | h
    · linarith [z.weightFive q hq h]
    · norm_num [h] at he
      linarith [z.excess_le]
  let o : Edge := univ \ q
  have ho : o.card + q.card = 14 := by
    simpa [o] using card_sdiff_add_card_eq_card (subset_univ q)
  have hout := z.outsideDeficit o ⟨q,hq⟩ (by
    intro x hx p hp
    simp only [hg, mem_singleton] at hp
    subst p
    exact (mem_sdiff.mp hx).2)
  have height : (8 : ℝ) ≤ o.card := by
    exact_mod_cast (show 8 ≤ o.card by omega)
  linarith

private theorem high_pair (q r : Edge) (hne : q ≠ r) (hg : z.G = {q,r})
    (hF : z.F.card = 12) : q.card = 5 ∧ r.card = 5 := by
  have hq : q ∈ z.G := by simp [hg]
  have hr : r ∈ z.G := by simp [hg]
  have pq := (z.hw q (z.highSubset hq)).le
  have pr := (z.hw r (z.highSubset hr)).le
  have hm : z.H = z.w q + z.w r := by simp [H, hg, hne]
  have he : z.E = ((q.card : ℝ) - 4) * z.w q + ((r.card : ℝ) - 4) * z.w r := by
    simp [z.excessHigh, hg, hne]
  have hd : z.D = z.H - 2640 := by norm_num [D, hF]; ring
  have hH : 3860 ≤ z.H := by linarith [z.deficit_min]
  have minq := (z.mem_G.mp hq).2
  have minr := (z.mem_G.mp hr).2
  have six (a b : Edge) (ha : a ∈ z.G) (h5 : a.card = 5) (hb : 6 ≤ b.card)
      (hbpos : 0 ≤ z.w b) (hm : z.H = z.w a + z.w b)
      (he : z.E = z.w a + ((b.card : ℝ) - 4) * z.w b)
      (hpair : z.G = {a,b}) : False := by
    have hwa := z.weightFive a ha h5
    have hwb : 1157 ≤ z.w b := by linarith
    have hb6 : b.card = 6 := by
      by_contra bad
      have hh : (7 : ℝ) ≤ b.card := by exact_mod_cast (show 7 ≤ b.card by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hbpos, z.excess_le]
    norm_num [hb6] at he
    let o : Edge := univ \ (a ∪ b)
    have hbG : b ∈ z.G := by simp [hpair]
    have hinter := Finset.card_pos.mpr (z.hi a (z.highSubset ha) b (z.highSubset hbG))
    have hu := card_union_add_card_inter a b
    have ho : o.card + (a ∪ b).card = 14 := by
      simpa [o] using card_sdiff_add_card_eq_card (subset_univ (a ∪ b))
    have ho4 : (4 : ℝ) ≤ o.card := by exact_mod_cast (show 4 ≤ o.card by omega)
    have hout := z.outsideDeficit o ⟨a,ha⟩ (by
      intro x hx p hp
      have hno := (mem_sdiff.mp hx).2
      simp only [hpair, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact fun h => hno (mem_union_left _ h)
      · exact fun h => hno (mem_union_right _ h))
    linarith [z.excess_le]
  by_cases hq5 : q.card = 5
  · refine ⟨hq5, ?_⟩
    by_contra bad
    apply six q r hq hq5 (by omega) pr hm _ hg
    norm_num [hq5] at he
    exact he
  by_cases hr5 : r.card = 5
  · exfalso
    apply six r q hr hr5 (by omega) pq (by linarith) _ (hg.trans (pair_comm q r))
    norm_num [hr5] at he
    linarith only [he]
  have sq : (6 : ℝ) ≤ q.card := by exact_mod_cast (show 6 ≤ q.card by omega)
  have sr : (6 : ℝ) ≤ r.card := by exact_mod_cast (show 6 ≤ r.card by omega)
  exfalso
  nlinarith [mul_nonneg (sub_nonneg.mpr sq) pq, mul_nonneg (sub_nonneg.mpr sr) pr, z.excess_le]

theorem two_quints_of_many (hf : 12 ≤ z.F.card) :
    z.F.card = 12 ∧ ∃ q r : Edge, q ≠ r ∧ z.G = {q,r} ∧ q.card = 5 ∧ r.card = 5 := by
  have cards := z.card_parts
  have hs := z.hs
  have two : z.G.card = 2 := by
    by_contra bad
    by_cases zero : z.G.card = 0
    · have empty := card_eq_zero.mp zero
      have hm : z.H = 0 := by simp [H, empty]
      have hf14 : (z.F.card : ℝ) ≤ 14 := by exact_mod_cast (show z.F.card ≤ 14 by omega)
      have hd : z.D = 1504 * (z.F.card : ℝ) - 20688 := by simp [D, hm]
      linarith [z.deficit_min]
    · obtain ⟨q,hq⟩ := card_eq_one.mp (show z.G.card = 1 by omega)
      exact z.one_high_impossible q hq
  obtain ⟨q,r,hne,hg⟩ := card_eq_two.mp two
  have h12 : z.F.card = 12 := by omega
  exact ⟨h12,q,r,hne,hg,z.high_pair q r hne hg h12⟩

end Mills018.Threshold.Near
