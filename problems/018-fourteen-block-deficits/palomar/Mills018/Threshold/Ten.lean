module

public import Mills018.Threshold.CountBase

@[expose] public section

open Finset L14

namespace Mills018.Threshold.Near

variable (z : Near)

private theorem sumDegreeOn (q : Edge) :
    (∑ i ∈ q, (z.degree i : ℝ)) = ∑ p ∈ z.F, ((q ∩ p).card : ℝ) := by
  simpa only [z.degreeAsLoad, mul_one] using sumLoadsOn z.F (fun _ => 1) q

private theorem fourDegreeCount (hF : z.F.card = 10) (hD : z.D ≤ 56) :
    4 ≤ (univ.filter (fun i => z.degree i = 4)).card := by
  let d (i : Fin 14) : ℝ := z.degree i
  let a : Edge := univ.filter (fun i => z.degree i = 4)
  have hsum : (∑ i, d i) = 40 := by
    calc
      _ = ∑ p ∈ z.F, ((univ ∩ p).card : ℝ) := z.sumDegreeOn univ
      _ = ∑ _p ∈ z.F, (4 : ℝ) := by
        apply sum_congr rfl
        intro p hp
        simp [(z.mem_F.mp hp).2]
      _ = _ := by norm_num [hF, sum_const, nsmul_eq_mul]
  have hsq : 130 ≤ ∑ i, d i ^ 2 := by
    have hmoment : (∑ i, d i ^ 2) = ∑ p ∈ z.F, ∑ i ∈ p, d i := by
      simpa only [pow_two, d, z.degreeAsLoad, one_mul] using weightedSumLoads z.F (fun _ => 1) d
    rw [hmoment]
    calc
      _ = ∑ _p ∈ z.F, (13 : ℝ) := by norm_num [hF, sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun p hp => by
        have h := z.sumDegreesOnFour p hp
        norm_num [hF, d] at h ⊢
        exact h
  have hsumI : (∑ i : Fin 14, if i ∈ a then (3 : ℝ) else 0) = 3 * (a.card : ℝ) := by
    rw [← sum_filter]
    simp [sum_const, nsmul_eq_mul, mul_comm]
  have hpoint (i : Fin 14) : d i ^ 2 ≤ 4 * d i - 3 + if i ∈ a then (3 : ℝ) else 0 := by
    have hlo := z.fourAtVertex i
    have hhi := z.fourDegreeLe (by linarith) i
    interval_cases h : z.degree i <;> norm_num [a, d, h]
  have hb := sum_le_sum (fun i (_ : i ∈ (univ : Edge)) => hpoint i)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, hsumI] at hb
  norm_num [sum_const, nsmul_eq_mul] at hb
  exact_mod_cast (show (4 : ℝ) ≤ (a.card : ℝ) by linarith)

private theorem tenthHighOverlap :
    (∑ q ∈ z.G, z.w q * ((∑ i ∈ q, (z.degree i : ℝ)) - (z.F.card : ℝ))) ≤ 3 * z.D := by
  have hrow (p : Edge) (hp : p ∈ z.F) :
      (∑ q ∈ z.G, (((p ∩ q).card : ℝ) - 1) * z.w q) ≤ 3 * z.deficit p := by
    apply le_trans _ (z.overlap p hp)
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun q hq => mem_erase.mpr ⟨ne_of_mem_of_not_mem hq
        (fun h => disjoint_left.mp z.disjointFG hp h), z.highSubset hq⟩
    · intro q hq _
      have hcard : (1 : ℝ) ≤ ((p ∩ q).card : ℝ) := by
        exact_mod_cast card_pos.mpr (z.hi p (z.fourSubset hp) q (mem_erase.mp hq).2)
      exact mul_nonneg (sub_nonneg.mpr hcard) (z.hw q (mem_erase.mp hq).2).le
  calc
    _ = ∑ q ∈ z.G, ∑ p ∈ z.F, (((p ∩ q).card : ℝ) - 1) * z.w q := by
      apply sum_congr rfl
      intro q _
      rw [z.sumDegreeOn q, ← sum_mul, mul_comm]
      rw [show (z.F.card : ℝ) = ∑ _p ∈ z.F, (1 : ℝ) by simp, ← sum_sub_distrib]
      simp only [inter_comm]
    _ = ∑ p ∈ z.F, ∑ q ∈ z.G, (((p ∩ q).card : ℝ) - 1) * z.w q := sum_comm
    _ ≤ ∑ p ∈ z.F, 3 * z.deficit p := sum_le_sum hrow
    _ = _ := by rw [← mul_sum, z.sum_deficit]

/-- The excess available with ten fours cannot supply their degree-four vertices. -/
theorem manyFour : 11 ≤ z.F.card := by
  by_contra! hFsmall
  have hF : z.F.card = 10 := by have := z.manyFourRaw; omega
  let a : Edge := univ.filter (fun i => z.degree i = 4)
  let light := z.G.filter (fun q => z.w q ≤ 420)
  have hDnonneg : 0 ≤ z.D := by
    rw [← z.sum_deficit]
    exact sum_nonneg z.deficitNonneg
  have hDH : z.D = z.H - 8176 := by norm_num [D, hF]; ring
  have hHlo : 8176 ≤ z.H := by linarith
  have hD : z.D ≤ 56 := by linarith [z.high_le_excess, z.excess_le]
  have hS : z.S ≤ 56 := by
    norm_num [S]
    linarith [z.high_le_excess]
  have hload (i : Fin 14) (hi : i ∈ a) : 308 ≤ load z.G z.w i ∧ load z.G z.w i ≤ 420 := by
    have hdi : z.degree i = 4 := (mem_filter.mp hi).2
    have hpart := z.sum_parts (fun p => if i ∈ p then z.w p else 0)
    change load z.F z.w i + load z.G z.w i = load z.s z.w i at hpart
    have hdef : load z.F z.deficit i ≤ z.D := by
      unfold load
      rw [← sum_filter, ← z.sum_deficit]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => z.deficitNonneg p hp)
    have hdef0 := loadNonneg z.F z.deficit z.deficitNonneg i
    have hdi' := z.deficitAt i
    norm_num [hdi] at hdi'
    have hs := single_le_sum (f := z.slack) (fun j _ => z.slackNonneg j) (mem_univ i)
    rw [z.sum_slack] at hs
    unfold slack at hs
    constructor <;> linarith [z.hc i]
  have hsmallW (q : Edge) (hq : q ∈ z.G) : z.w q ≤ 4011 := by
    by_cases hr : q.card = 5
    · exact z.weightFive q hq hr
    · have hex : z.w q ≤ ((q.card : ℝ) - 5) * z.w q := by
        have hr6 : 6 ≤ q.card := by have := (z.mem_G.mp hq).2; omega
        have hr6' : (6 : ℝ) ≤ (q.card : ℝ) := by exact_mod_cast hr6
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (q.card : ℝ) - 5 by linarith)
            (z.hw q (z.highSubset hq)).le
      have hsum : (((q.card : ℝ) - 5) * z.w q) ≤ z.E - z.H := by
        rw [z.excessHigh, H, ← sum_sub_distrib]
        have heq (p : Edge) : ((p.card : ℝ) - 4) * z.w p - z.w p =
            ((p.card : ℝ) - 5) * z.w p := by ring
        simp only [heq]
        apply single_le_sum _ hq
        intro p hp
        have hr5 : 5 ≤ p.card := by have := (z.mem_G.mp hp).2; omega
        have hr5' : (5 : ℝ) ≤ (p.card : ℝ) := by exact_mod_cast hr5
        exact mul_nonneg (sub_nonneg.mpr hr5') (z.hw p (z.highSubset hp)).le
      linarith [z.excess_le]
  have hg4 : z.G.card ≤ 4 := by have := z.card_parts; have := z.hs; omega
  have hLight : light.card ≤ 2 := by
    by_contra! hl
    let heavy := z.G.filter (fun q => ¬ z.w q ≤ 420)
    have hcards : light.card + heavy.card = z.G.card :=
      card_filter_add_card_filter_not (s := z.G) (fun q => z.w q ≤ 420)
    have hheavy : heavy.card ≤ 1 := by omega
    have hheavyR : (heavy.card : ℝ) ≤ 1 := by exact_mod_cast hheavy
    have hgR : (z.G.card : ℝ) ≤ 4 := by exact_mod_cast hg4
    have hup : z.H ≤ 420 * (z.G.card : ℝ) + 4011 * (heavy.card : ℝ) := by
      unfold H
      calc
        _ ≤ ∑ q ∈ z.G, (420 + if ¬ z.w q ≤ 420 then (4011 : ℝ) else 0) := by
          apply sum_le_sum
          intro q hq
          by_cases hw : z.w q ≤ 420
          · simp [hw]
          · simp [hw]
            linarith [hsmallW q hq]
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter]
          simp [heavy, sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hI (q : Edge) (hq : q ∈ z.G) : 10 ≤ ∑ i ∈ q, (z.degree i : ℝ) := by
    rw [z.sumDegreeOn]
    calc
      _ = ∑ _p ∈ z.F, (1 : ℝ) := by simp [hF]
      _ ≤ _ := sum_le_sum fun p hp => by
        exact_mod_cast card_pos.mpr (z.hi q (z.highSubset hq) p (z.fourSubset hp))
  have hIv (q : Edge) (hq : q ∈ z.G) :
      5 + 3 * ((a ∩ q).card : ℝ) ≤ ∑ i ∈ q, (z.degree i : ℝ) := by
    have hp : 5 ≤ q.card := by have := (z.mem_G.mp hq).2; omega
    have hpR : (5 : ℝ) ≤ (q.card : ℝ) := by exact_mod_cast hp
    calc
      _ ≤ (q.card : ℝ) + 3 * ((a ∩ q).card : ℝ) := by linarith
      _ = ∑ i ∈ q, (1 + if i ∈ a then (3 : ℝ) else 0) := by
        rw [sum_add_distrib, ← sum_filter]
        simp [sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm, mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => by
        by_cases hi : i ∈ a
        · norm_num [hi, (mem_filter.mp hi).2]
        · simp only [hi, ite_false, add_zero]
          exact_mod_cast z.fourAtVertex i
  have hpoint (q : Edge) (hq : q ∈ z.G) :
      ((a ∩ q).card : ℝ) * z.w q ≤ (if z.w q ≤ 420 then (420 : ℝ) else 0) +
        z.w q * ((∑ i ∈ q, (z.degree i : ℝ)) - 10) := by
    have hw := (z.hw q (z.highSubset hq)).le
    have hi := hI q hq
    by_cases hl : z.w q ≤ 420
    · rw [ite_eq_left hl]
      by_cases hb : (a ∩ q).card ≤ 1
      · have hb' : ((a ∩ q).card : ℝ) ≤ 1 := by exact_mod_cast hb
        have hbw := mul_le_mul_of_nonneg_right hb' hw
        have hn := mul_nonneg hw (sub_nonneg.mpr hi)
        linarith
      · have hb' : (2 : ℝ) ≤ ((a ∩ q).card : ℝ) := by
          exact_mod_cast (show 2 ≤ (a ∩ q).card by omega)
        have hi' := hIv q hq
        have hstep : ((a ∩ q).card : ℝ) ≤ 1 + ((∑ i ∈ q, (z.degree i : ℝ)) - 10) := by linarith
        have hmul := mul_le_mul_of_nonneg_right hstep hw
        rw [add_mul, one_mul, mul_comm _ (z.w q)] at hmul
        linarith
    · have hempty : a ∩ q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hia, hiq⟩ := mem_inter.mp hi
        have hwload : z.w q ≤ load z.G z.w i := by
          have hsingle := single_le_sum (f := fun p => if i ∈ p then z.w p else 0)
            (fun p hp => ite_nonneg (z.hw p (z.highSubset hp)).le le_rfl) hq
          simpa [load, hiq] using hsingle
        exact hl (hwload.trans (hload i hia).2)
      simpa [hl, hempty] using mul_nonneg hw (sub_nonneg.mpr hi)
  have hlo : 308 * (a.card : ℝ) ≤ ∑ i ∈ a, load z.G z.w i := by
    calc
      _ = ∑ _i ∈ a, (308 : ℝ) := by simp [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => (hload i hi).1
  have hup : (∑ i ∈ a, load z.G z.w i) ≤ 420 * (light.card : ℝ) + 3 * z.D := by
    rw [sumLoadsOn]
    calc
      _ ≤ ∑ q ∈ z.G, ((if z.w q ≤ 420 then (420 : ℝ) else 0) +
          z.w q * ((∑ i ∈ q, (z.degree i : ℝ)) - 10)) := sum_le_sum hpoint
      _ = 420 * (light.card : ℝ) +
          ∑ q ∈ z.G, z.w q * ((∑ i ∈ q, (z.degree i : ℝ)) - 10) := by
        rw [sum_add_distrib, ← sum_filter]
        simp [light, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := add_le_add (le_refl _) (by simpa [hF] using z.tenthHighOverlap)
  have ha : (4 : ℝ) ≤ (a.card : ℝ) := by exact_mod_cast z.fourDegreeCount hF hD
  have hl : (light.card : ℝ) ≤ 2 := by exact_mod_cast hLight
  linarith

end Mills018.Threshold.Near
