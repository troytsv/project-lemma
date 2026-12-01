module

public import L14.ThresholdCore

@[expose] public section

open Finset

open L14
namespace Mills018.Threshold

/-- A sparse positive intersecting distribution on the cap-6300 test of mass 20688. -/
structure Near where
  s : Finset Edge
  w : Edge → ℝ
  hs : s.card ≤ 14
  hi : Intersecting s
  hw : ∀ p ∈ s, 0 < w p
  hm : (∑ p ∈ s, w p) = 20688
  hc : ∀ i, load s w i ≤ 6300

namespace Near

def W (_z : Near) : ℝ := 20688

variable (z : Near)

@[simp] theorem W_eq : z.W = 20688 := rfl

theorem hW : 20688 ≤ z.W := le_rfl

theorem mass_eq_W : (∑ p ∈ z.s, z.w p) = z.W := z.hm

def F : Finset Edge := z.s.filter (fun p => p.card = 4)

def G : Finset Edge := z.s.filter (fun p => 4 < p.card)

noncomputable def H : ℝ := ∑ p ∈ z.G, z.w p

noncomputable def D : ℝ := 1504 * (z.F.card : ℝ) - z.W + z.H

noncomputable def E : ℝ := ∑ p ∈ z.s, ((p.card : ℝ) - 4) * z.w p

noncomputable def S : ℝ := 88200 - 4 * z.W - z.E

noncomputable def deficit (p : Edge) : ℝ := 1504 - z.w p

noncomputable def slack (i : Fin 14) : ℝ := 6300 - load z.s z.w i

def degree (i : Fin 14) : ℕ := (z.F.filter (fun p => i ∈ p)).card

theorem rankMin (p : Edge) (hp : p ∈ z.s) : 4 ≤ p.card := by
  have hn : p.Nonempty := by simpa using z.hi p hp p hp
  have hcard : (1 : ℝ) ≤ (p.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have hnonneg := mul_nonneg (sub_nonneg.mpr hcard) (z.hw p hp).le
  have hcap := edgeCapacity z.s z.w z.W 6300 z.hi (fun p hp => (z.hw p hp).le) z.mass_eq_W z.hc p hp
  by_contra! hsmall
  have hsmallNat : p.card ≤ 3 := by omega
  have hsmallReal : (p.card : ℝ) ≤ 3 := by exact_mod_cast hsmallNat
  linarith [z.hW]

theorem mem_F {p : Edge} : p ∈ z.F ↔ p ∈ z.s ∧ p.card = 4 := Finset.mem_filter

theorem mem_G {p : Edge} : p ∈ z.G ↔ p ∈ z.s ∧ 4 < p.card := Finset.mem_filter

theorem fourSubset : z.F ⊆ z.s := filter_subset _ _

theorem highSubset : z.G ⊆ z.s := filter_subset _ _

theorem disjointFG : Disjoint z.F z.G := by
  apply disjoint_left.mpr
  intro p hp hq
  have hfour := (z.mem_F.mp hp).2
  have hhigh := (z.mem_G.mp hq).2
  omega

theorem unionFG : z.F ∪ z.G = z.s := by
  ext p
  simp only [mem_union, z.mem_F, z.mem_G]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hp
    have hrank := z.rankMin p hp
    rcases eq_or_lt_of_le hrank with h | h
    · exact Or.inl ⟨hp, h.symm⟩
    · exact Or.inr ⟨hp, h⟩

theorem card_parts : z.F.card + z.G.card = z.s.card := by
  rw [← card_union_of_disjoint z.disjointFG, z.unionFG]

theorem sum_parts (f : Edge → ℝ) :
    (∑ p ∈ z.F, f p) + (∑ p ∈ z.G, f p) = ∑ p ∈ z.s, f p := by
  rw [← sum_union z.disjointFG, z.unionFG]

theorem mass_parts : (∑ p ∈ z.F, z.w p) + z.H = z.W := (z.sum_parts z.w).trans z.mass_eq_W

theorem weightFour (p : Edge) (hp : p ∈ z.F) : z.w p ≤ 1504 := by
  obtain ⟨hps, hr⟩ := z.mem_F.mp hp
  have h := edgeCapacity z.s z.w z.W 6300 z.hi (fun p hp => (z.hw p hp).le) z.mass_eq_W z.hc p hps
  norm_num [hr] at h
  linarith [z.hW]

theorem weightFive (p : Edge) (hp : p ∈ z.G) (hr : p.card = 5) : z.w p ≤ 2703 := by
  have h := edgeCapacity z.s z.w z.W 6300 z.hi (fun p hp => (z.hw p hp).le) z.mass_eq_W z.hc p
    (z.highSubset hp)
  norm_num [hr] at h
  linarith [z.hW]

theorem slackNonneg (i : Fin 14) : 0 ≤ z.slack i := sub_nonneg.mpr (z.hc i)

theorem deficitNonneg (p : Edge) (hp : p ∈ z.F) : 0 ≤ z.deficit p := sub_nonneg.mpr (z.weightFour p hp)

theorem sum_deficit : (∑ p ∈ z.F, z.deficit p) = z.D := by
  unfold deficit D
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith [z.mass_parts]

theorem sum_slack : (∑ i, z.slack i) = z.S := by
  unfold slack S E
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sumLoadsOn, univ_inter, sub_mul, ← mul_sum, z.mass_eq_W]
  push_cast
  ring

theorem slack_sum_nonneg : 0 ≤ z.S := by
  rw [← z.sum_slack]
  exact sum_nonneg fun i _ => z.slackNonneg i

theorem high_le_excess : z.H ≤ z.E := by
  unfold H E G
  rw [sum_filter]
  apply sum_le_sum
  intro p hp
  by_cases hr : 4 < p.card
  · have hfive : 5 ≤ p.card := by omega
    have hfiveReal : (5 : ℝ) ≤ (p.card : ℝ) := by exact_mod_cast hfive
    simpa only [ite_eq_left hr, one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (p.card : ℝ) - 4 by linarith) (z.hw p hp).le
  · have hfourReal : (4 : ℝ) ≤ (p.card : ℝ) := by exact_mod_cast z.rankMin p hp
    simpa only [ite_eq_right hr] using mul_nonneg (sub_nonneg.mpr hfourReal) (z.hw p hp).le

theorem excess_le : z.E ≤ 5448 := by
  have hs := z.slack_sum_nonneg
  unfold S at hs
  linarith [z.hW]

theorem manyFour : 11 ≤ z.F.card := by
  by_contra! h
  have hn : z.F.card ≤ 10 := by omega
  have hnR : (z.F.card : ℝ) ≤ 10 := by exact_mod_cast hn
  have hfourMass : (∑ p ∈ z.F, z.w p) ≤ (z.F.card : ℝ) * 1504 := by
    calc
      _ ≤ ∑ _p ∈ z.F, (1504 : ℝ) := sum_le_sum fun p hp => z.weightFour p hp
      _ = _ := by simp [sum_const, nsmul_eq_mul]
  linarith [z.mass_parts, z.high_le_excess.trans z.excess_le, z.hW]

theorem loadLower (i : Fin 14) : 852 + z.E ≤ load z.s z.w i := by
  have h := single_le_sum (f := z.slack) (fun j _ => z.slackNonneg j) (mem_univ i)
  rw [z.sum_slack] at h
  unfold slack S at h
  linarith [z.hW]

theorem fourAtVertex (i : Fin 14) : 0 < z.degree i := by
  by_contra! h
  have hz : (z.F.filter (fun p => i ∈ p)).card = 0 := by
    unfold degree at h
    omega
  have hno (p : Edge) (hp : p ∈ z.F) : i ∉ p := by
    intro hi
    have ht : p ∈ z.F.filter (fun q => i ∈ q) := mem_filter.mpr ⟨hp, hi⟩
    exact (notMem_empty p) (card_eq_zero.mp hz ▸ ht)
  have hload : load z.s z.w i ≤ z.H := by
    unfold load H
    rw [← z.sum_parts]
    have hvanish : (∑ p ∈ z.F, if i ∈ p then z.w p else 0) = 0 := by
      exact sum_eq_zero fun p hp => ite_eq_right (hno p hp)
    rw [hvanish, zero_add]
    apply sum_le_sum
    intro p hp
    split_ifs
    · exact le_rfl
    · exact (z.hw p (z.highSubset hp)).le
  linarith [z.loadLower i, z.high_le_excess]

theorem star (x : Fin 14) (hx : ∀ p ∈ z.G, x ∉ p) : 5 ≤ z.degree x := by
  have hfour (p : Edge) (hp : p ∈ z.s) (hpx : x ∈ p) : p.card = 4 := by
    have hrank := z.rankMin p hp
    by_contra! hneq
    exact hx p (z.mem_G.mpr ⟨hp, by omega⟩) hpx
  have hstar := rankFourStar z.s z.w z.W 6300 z.hi (fun p hp => (z.hw p hp).le) z.mass_eq_W
    (by linarith [z.hW]) z.hc z.rankMin x hfour
  have heq : z.F.filter (fun p => x ∈ p) = z.s.filter (fun p => x ∈ p) := by
    ext p
    constructor
    · intro hp
      exact mem_filter.mpr ⟨z.fourSubset (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    · intro hp
      obtain ⟨hps, hpx⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨z.mem_F.mpr ⟨hps, hfour p hps hpx⟩, hpx⟩
  simpa only [degree, heq] using hstar

theorem overlap (p : Edge) (hp : p ∈ z.F) :
    (∑ q ∈ z.s.erase p, (((p ∩ q).card : ℝ) - 1) * z.w q) ≤ 3 * z.deficit p := by
  obtain ⟨hps, hr⟩ := z.mem_F.mp hp
  have h := sumLoadsCap z.s z.w 6300 z.hc p
  rw [edgeLoadOverlap z.s z.w z.W z.mass_eq_W p hps] at h
  norm_num [hr, deficit] at h ⊢
  linarith [z.hW]




theorem deficitAt (x : Fin 14) :
    load z.F z.deficit x + load z.F z.w x = 1504 * (z.degree x : ℝ) := by
  simp only [load, ← sum_filter, deficit, sum_sub_distrib, sum_const, nsmul_eq_mul, degree]
  ring

theorem lowCap (x : Fin 14) : load z.F z.w x ≤ 6300 := by
  have h := z.sum_parts (fun p => if x ∈ p then z.w p else 0)
  change load z.F z.w x + load z.G z.w x = load z.s z.w x at h
  linarith [z.hc x, loadNonneg z.G z.w (fun p hp => (z.hw p (z.highSubset hp)).le) x]

/-- Each vertex outside all high edges receives at least four units of low-edge deficit.
A four-edge can spend its deficit at most three times outside. -/
theorem outsideDeficit (o : Edge) (hg : z.G.Nonempty)
    (ho : ∀ x ∈ o, ∀ q ∈ z.G, x ∉ q) : 1220 * (o.card : ℝ) ≤ 3 * z.D := by
  obtain ⟨q,hq⟩ := hg
  have lower (x : Fin 14) (hx : x ∈ o) : 1220 ≤ load z.F z.deficit x := by
    have hd : (5 : ℝ) ≤ (z.degree x : ℝ) := by exact_mod_cast z.star x (ho x hx)
    linarith [z.deficitAt x, z.lowCap x]
  have upper (p : Edge) (hp : p ∈ z.F) : (o ∩ p).card ≤ 3 := by
    obtain ⟨x,hx⟩ := z.hi p (z.fourSubset hp) q (z.highSubset hq)
    obtain ⟨hxp,hxq⟩ := mem_inter.mp hx
    have hxnot : x ∉ o := fun hxo => ho x hxo q hq hxq
    have hsub : o ∩ p ⊆ p.erase x := by
      intro y hy
      obtain ⟨hyo,hyp⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨fun heq => hxnot (heq ▸ hyo), hyp⟩
    simpa only [card_erase_of_mem hxp, (z.mem_F.mp hp).2] using card_le_card hsub
  calc
    _ = ∑ _x ∈ o, (1220 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ x ∈ o, load z.F z.deficit x := sum_le_sum lower
    _ = _ := sumLoadsOn z.F z.deficit o
    _ ≤ ∑ p ∈ z.F, 3 * z.deficit p := sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast upper p hp) (z.deficitNonneg p hp)
    _ = _ := by rw [← mul_sum, z.sum_deficit]

theorem excessHigh : z.E = ∑ p ∈ z.G, ((p.card : ℝ) - 4) * z.w p := by
  unfold E
  rw [← z.sum_parts]
  have h : (∑ p ∈ z.F, ((p.card : ℝ) - 4) * z.w p) = 0 := by
    apply sum_eq_zero
    intro p hp
    simp [(z.mem_F.mp hp).2]
  rw [h, zero_add]




private theorem degreeAsLoad (z : Near) (i : Fin 14) :
    load z.F (fun _ => 1) i = (z.degree i : ℝ) := by
  simp [load, Near.degree]

private theorem fourDegreeLe (z : Near) (hD : z.D < 1220) (i : Fin 14) :
    z.degree i ≤ 4 := by
  let pencil := z.F.filter (fun p => i ∈ p)
  have hsub : pencil ⊆ z.F := filter_subset _ _
  have hcap : (∑ p ∈ pencil, z.w p) ≤ 6300 := by
    apply le_trans _ (z.hc i)
    rw [load, ← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpF, hi⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨z.fourSubset hpF, hi⟩
    · intro p hp _
      exact (z.hw p (mem_filter.mp hp).1).le
  have hdef : (∑ p ∈ pencil, z.deficit p) ≤ z.D := by
    rw [← z.sum_deficit]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => z.deficitNonneg p hp)
  have hmass : (∑ p ∈ pencil, z.w p) =
      1504 * (z.degree i : ℝ) - ∑ p ∈ pencil, z.deficit p := by
    simp [Near.deficit, Near.degree, pencil, sum_sub_distrib, nsmul_eq_mul]
    ring
  by_contra! h
  have hfive : (5 : ℝ) ≤ (z.degree i : ℝ) := by exact_mod_cast (show 5 ≤ z.degree i by omega)
  linarith

private theorem sumDegreesOnFour (z : Near) (p : Edge) (hp : p ∈ z.F) :
    (z.F.card : ℝ) + 3 ≤ ∑ i ∈ p, (z.degree i : ℝ) := by
  have hmass : (∑ q ∈ z.F, (1 : ℝ)) = (z.F.card : ℝ) := by simp
  have h := edgeLoadLower z.F (fun _ => 1) (z.F.card : ℝ) (z.hi.mono z.fourSubset)
    (fun _ _ => zero_le_one) hmass p hp
  have hcard := (z.mem_F.mp hp).2
  norm_num [hcard, degreeAsLoad] at h
  exact h

/-- A support with at least eleven rank-four edges must have total four-deficit at least four. -/
theorem false_of_deficit_lt (z : Near) (hD : z.D < 1220) : False := by
  have hflo : 11 ≤ z.F.card := z.manyFour
  have hfhi : z.F.card ≤ 14 := (card_le_card z.fourSubset).trans z.hs
  let d (i : Fin 14) : ℝ := z.degree i
  let δ (i : Fin 14) : ℝ := 4 - d i
  have hmax (i : Fin 14) : d i ≤ 4 := by
    change (z.degree i : ℝ) ≤ 4
    exact_mod_cast fourDegreeLe z hD i
  have hδ (i : Fin 14) : 0 ≤ δ i := sub_nonneg.mpr (hmax i)
  have hmin (i : Fin 14) : (z.F.card : ℝ) - 9 ≤ d i := by
    obtain ⟨p, hp⟩ := card_pos.mp (z.fourAtVertex i)
    obtain ⟨hpF, hip⟩ := mem_filter.mp hp
    have hcard : (p.erase i).card = 3 := by rw [card_erase_of_mem hip, (z.mem_F.mp hpF).2]
    have herase : (∑ j ∈ p.erase i, d j) ≤ 12 := calc
      _ ≤ ∑ _j ∈ p.erase i, (4 : ℝ) := sum_le_sum fun j _ => hmax j
      _ = _ := by norm_num [sum_const, nsmul_eq_mul, hcard]
    have hsum := sumDegreesOnFour z p hpF
    change (z.F.card : ℝ) + 3 ≤ ∑ j ∈ p, d j at hsum
    rw [← sum_erase_add p d hip] at hsum
    linarith
  have hdouble (g : Fin 14 → ℝ) :
      (∑ i, g i * d i) = ∑ p ∈ z.F, ∑ i ∈ p, g i := by
    simpa only [d, degreeAsLoad, one_mul] using weightedSumLoads z.F (fun _ => 1) g
  have hdsum : (∑ i, d i) = 4 * (z.F.card : ℝ) := by
    have h := hdouble (fun _ => 1)
    rw [show (∑ p ∈ z.F, ∑ _i ∈ p, (1 : ℝ)) = ∑ _p ∈ z.F, (4 : ℝ) by
      apply sum_congr rfl
      intro p hp
      norm_num [sum_const, nsmul_eq_mul, (z.mem_F.mp hp).2]] at h
    simpa [sum_const, nsmul_eq_mul, mul_comm] using h
  have hδsum : (∑ i, δ i) = 56 - 4 * (z.F.card : ℝ) := by
    norm_num [δ, sum_sub_distrib, hdsum, sum_const, nsmul_eq_mul]
  have hbelow : ((z.F.card : ℝ) - 9) * (56 - 4 * (z.F.card : ℝ)) ≤
      ∑ i, δ i * d i := by
    rw [← hδsum, mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_comm ((z.F.card : ℝ) - 9)]
      exact mul_le_mul_of_nonneg_left (hmin i) (hδ i)
  have habove : (∑ i, δ i * d i) ≤ (z.F.card : ℝ) * (13 - (z.F.card : ℝ)) := by
    rw [hdouble δ]
    calc
      _ ≤ ∑ _p ∈ z.F, (13 - (z.F.card : ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hline := sumDegreesOnFour z p hp
        norm_num [δ, d, sum_sub_distrib, sum_const, nsmul_eq_mul, (z.mem_F.mp hp).2]
        linarith
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have himpossible := hbelow.trans habove
  interval_cases z.F.card <;> norm_num at himpossible


theorem deficit_min : 1220 ≤ z.D := le_of_not_gt (z.false_of_deficit_lt)

end Near
end Mills018.Threshold
