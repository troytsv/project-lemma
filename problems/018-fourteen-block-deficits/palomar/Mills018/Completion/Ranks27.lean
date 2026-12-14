module

public import Mills018.Completion.Base27

@[expose] public section

open Finset L14

namespace Mills018.Threshold.End27.Near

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
  have hd : z.D = 100 * (z.F.card : ℝ) - z.W + z.w q := by simp [D, hm]
  have hw : 115 ≤ z.w q := by linarith [z.deficit_min,z.hW]
  have hpos := (z.hw q (z.highSubset hq)).le
  have hRank : q.card ≤ 7 := by
    by_contra! bad
    have hr : (8 : ℝ) ≤ q.card := by exact_mod_cast bad
    nlinarith [z.excess_le, mul_nonneg (sub_nonneg.mpr hr) hpos]
  have hb : z.w q ≤ 195 := by
    by_cases h : q.card = 5
    · linarith [z.weightFive q hq h]
    · have hmin := (z.mem_G.mp hq).2
      have hm6 : (6 : ℝ) ≤ q.card := by exact_mod_cast (show 6 ≤ q.card by omega)
      nlinarith only [he,z.excess_le,mul_nonneg (sub_nonneg.mpr hm6) hpos]
  let o : Edge := univ \ q
  have ho : o.card + q.card = 14 := by
    simpa [o] using card_sdiff_add_card_eq_card (subset_univ q)
  have hout := z.outsideDeficit o ⟨q,hq⟩ (by
    intro x hx p hp
    simp only [hg, mem_singleton] at hp
    subst p
    exact (mem_sdiff.mp hx).2)
  have height : (7 : ℝ) ≤ o.card := by
    exact_mod_cast (show 7 ≤ o.card by omega)
  linarith only [height,hout,hd,hf',hb,z.hW]

/-- The larger high edge saves at most one incidence per vertex, except that a
six-edge can save another at its vertices outside the quint. -/
private theorem quint_higher_impossible {a b : Edge} (hne : a ≠ b) (hg : z.G = {a,b})
    (hf : z.F.card = 12) (ha : a.card = 5) (hb : 6 ≤ b.card) : False := by
  have haG : a ∈ z.G := by simp [hg]
  have hbG : b ∈ z.G := by simp [hg]
  have h14 : z.s.card = 14 := by
    have h := z.card_parts
    simpa [hg,hne,hf] using h.symm
  have hm : z.H = z.w a + z.w b := by simp [H,hg,hne]
  have he : z.E = z.w a + ((b.card : ℝ) - 4) * z.w b := by
    rw [z.excessHigh,hg]
    norm_num [ha,hne]
  have hw := z.weightFive a haG ha
  have pos := z.hw b (z.highSubset hbG)
  have hd : z.D ≤ z.H - 120 := by norm_num [D,hf]; linarith only [z.hW]
  have hH : 215 ≤ z.H := by linarith only [hd,z.deficit_min]
  have upper (n : ℕ) (hn : n ≤ b.card) : z.w a + ((n:ℝ) - 4) * z.w b ≤ 390 := by
    have hcast : (n : ℝ) ≤ b.card := by exact_mod_cast hn
    linarith only [he,z.excess_le,mul_le_mul_of_nonneg_right hcast pos.le]
  have h6 : z.w a + 2 * z.w b ≤ 390 := by
    have h := upper 6 hb
    norm_num at h
    exact h
  have h9 : b.card ≤ 9 := by
    by_contra! bad
    have h := upper 10 bad
    norm_num at h
    linarith only [h,hw,hm,hH]
  have small (h : b.card ≠ 6) : z.w b < 105 := by
    have h7 := upper 7 (by omega)
    norm_num at h7
    linarith only [h7,hm,hH]
  let c := if b.card = 6 then b \ a else ∅
  have hc : b.card + c.card < 12 := by
    dsimp only [c]
    split
    · have hhit := card_pos.mpr (z.hi b (z.highSubset hbG) a (z.highSubset haG))
      have h := card_sdiff_add_card_inter b a
      omega
    · simp only [card_empty]
      omega
  have need (i : Fin 14) (n : ℕ)
      (ht : 100 * ((n:ℝ) - 1) + (if i ∈ a then z.w a else 0) +
        (if i ∈ b then z.w b else 0) < 405) : n ≤ z.degree i := by
    have h := z.sum_parts (fun p => if i ∈ p then z.w p else 0)
    change load z.F z.w i + load z.G z.w i = load z.s z.w i at h
    have hgload : load z.G z.w i =
        (if i ∈ a then z.w a else 0) + (if i ∈ b then z.w b else 0) := by
      simp [load,hg,hne]
    rw [z.tight h14,hgload] at h
    by_contra! bad
    have hcast : (z.degree i : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (show z.degree i + 1 ≤ n by omega)
    linarith only [h,ht,hcast,z.deficitAt i,loadNonneg z.F z.deficit z.deficitNonneg i]
  have point (i : Fin 14) (_ : i ∈ univ) :
      5 ≤ z.degree i + (if i ∈ a then 2 else 0) +
        (if i ∈ b then 1 else 0) + (if i ∈ c then 1 else 0) := by
    by_cases hia : i ∈ a
    · by_cases hib : i ∈ b
      · have h := need i 2 (by norm_num [hia,hib]; linarith only [h6,hw])
        simp only [hia,hib,ite_true]
        omega
      · have h := need i 3 (by norm_num [hia,hib]; linarith only [hw])
        simp only [hia,hib,ite_true,ite_false]
        omega
    · by_cases hib : i ∈ b
      · by_cases h : b.card = 6
        · have h3 := need i 3 (by
            norm_num [hia,hib]
            linarith only [h6,z.hw a (z.highSubset haG)])
          simp only [hia,hib,c,h,mem_sdiff,ite_true,ite_false,not_false_eq_true,and_self]
          omega
        · have h4 := need i 4 (by norm_num [hia,hib]; linarith only [small h])
          simp only [hia,hib,ite_true,ite_false]
          omega
      · have h := need i 5 (by norm_num [hia,hib])
        omega
  have hsum : ∑ i, z.degree i = 48 := by
    have ht := sumLoadsOn z.F (fun _ => (1 : ℝ)) univ
    have heq : ∑ p ∈ z.F, ((p.card : ℝ) * 1) = 48 := by
      calc
        _ = ∑ _p ∈ z.F, (4 : ℝ) := by
          apply sum_congr rfl
          intro p hp
          norm_num [(z.mem_F.mp hp).2]
        _ = _ := by norm_num [hf]
    simp only [z.degreeAsLoad,univ_inter,heq] at ht
    exact_mod_cast ht
  have count (u : Edge) (n : ℕ) :
      (∑ i : Fin 14, if i ∈ u then n else 0) = u.card * n := by
    rw [← sum_filter, show univ.filter (fun i => i ∈ u) = u by ext i; simp]
    simp
  have total := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hsum,count,count,count] at total
  norm_num [ha] at total
  omega

private theorem high_pair (q r : Edge) (hne : q ≠ r) (hg : z.G = {q,r})
    (hF : z.F.card = 12) : False := by
  have hq : q ∈ z.G := by simp [hg]
  have hr : r ∈ z.G := by simp [hg]
  have pq := (z.hw q (z.highSubset hq)).le
  have pr := (z.hw r (z.highSubset hr)).le
  have hm : z.H = z.w q + z.w r := by simp [H, hg, hne]
  have he : z.E = ((q.card : ℝ) - 4) * z.w q + ((r.card : ℝ) - 4) * z.w r := by
    simp [z.excessHigh, hg, hne]
  have hd : z.D ≤ z.H - 120 := by norm_num [D,hF]; linarith only [z.hW]
  have hH : 215 ≤ z.H := by linarith [z.deficit_min]
  have minq := (z.mem_G.mp hq).2
  have minr := (z.mem_G.mp hr).2
  by_cases hq5 : q.card = 5
  · by_cases hr5 : r.card = 5
    · have h14 : z.s.card = 14 := by
        have hc := z.card_parts
        simpa [hg,hF,hne] using hc.symm
      have hz : z.S = 0 := by
        rw [← z.sum_slack]
        simp [slack,z.tight h14]
      norm_num [hq5,hr5] at he
      unfold S at hz
      have sharp (p) (hp : p ∈ z.G) (rank : p.card = 5) : z.W + 4 * z.w p ≤ 2025 := by
        have cost := edgeCapacity z.s z.w z.W 405 z.hi
          (fun a ha => (z.hw a ha).le) z.hm z.hc p (z.highSubset hp)
        norm_num [rank] at cost
        linarith
      linarith only [hz,he,sharp q hq hq5,sharp r hr hr5,z.htop]
    · exact z.quint_higher_impossible hne hg hF hq5 (by omega)
  by_cases hr5 : r.card = 5
  · exact z.quint_higher_impossible hne.symm (hg.trans (pair_comm q r)) hF hr5 (by omega)
  have sq : (6 : ℝ) ≤ q.card := by exact_mod_cast (show 6 ≤ q.card by omega)
  have sr : (6 : ℝ) ≤ r.card := by exact_mod_cast (show 6 ≤ r.card by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr sq) pq, mul_nonneg (sub_nonneg.mpr sr) pr, z.excess_le]

/-- With the ten-edge case excluded and tightness at fourteen edges,
every sparse support in the mass interval [1320,9315/7) has exactly eleven four-edges. -/
theorem eleven : z.F.card = 11 := by
  have hlo := z.manyFour
  by_contra bad
  have hf : 12 ≤ z.F.card := by omega
  have cards := z.card_parts
  have hs := z.hs
  have two : z.G.card = 2 := by
    by_contra bad
    by_cases zero : z.G.card = 0
    · have empty := card_eq_zero.mp zero
      have hm : z.H = 0 := by simp [H, empty]
      have hf14 : (z.F.card : ℝ) ≤ 14 := by exact_mod_cast (show z.F.card ≤ 14 by omega)
      have hd : z.D = 100 * (z.F.card : ℝ) - z.W := by simp [D, hm]
      linarith [z.deficit_min,z.hW]
    · obtain ⟨q,hq⟩ := card_eq_one.mp (show z.G.card = 1 by omega)
      exact z.one_high_impossible q hq
  obtain ⟨q,r,hne,hg⟩ := card_eq_two.mp two
  have h12 : z.F.card = 12 := by omega
  exact z.high_pair q r hne hg h12

end Mills018.Threshold.End27.Near
